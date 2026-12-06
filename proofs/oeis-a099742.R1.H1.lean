import OMAReductions.R_oeis_a099742_R1

-- Step oeis-a099742.R1.H1: hypothesis H1 of reduction oeis-a099742.R1
-- Credit: @pankajarm (maha2)

namespace A099742Cert

open OMA.S_oeis_a099742

inductive PrimCert where
  | small : PrimCert
  | pock : ℕ → List (ℕ × ℕ × ℕ × ℕ × PrimCert) → PrimCert

def smallPrimes503 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]

def sievePrimes6 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

def isPrimeSmall (n : ℕ) : Bool :=
  Nat.blt 1 n &&
  smallPrimes503.all fun p => Nat.blt n (p * p) || (n % p != 0)

def powModFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
      if e == 0 then acc % m
      else
        let acc' := if e % 2 == 1 then (acc * b) % m else acc
        powModFuel m fuel ((b * b) % m) (e / 2) acc'

def powMod (a e m : ℕ) : ℕ := powModFuel m 50 (a % m) e 1

def isStrictIncQ : List (ℕ × ℕ × ℕ × ℕ × PrimCert) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a.1 b.1 && isStrictIncQ (b :: rest)

def prodQPow : List (ℕ × ℕ × ℕ × ℕ × PrimCert) → ℕ
  | [] => 1
  | (q, e, _, _, _) :: rest => q ^ e * prodQPow rest

mutual
  def checkPrimCert (N : ℕ) : PrimCert → Bool
    | PrimCert.small => Nat.blt N 250001 && isPrimeSmall N
    | PrimCert.pock F ws =>
        Nat.blt 1 N && Nat.blt N 1125899906842624 &&
        ((N - 1) % F == 0) && Nat.blt N (F * F) &&
        isStrictIncQ ws && (F == prodQPow ws) &&
        checkWS N ws

  def checkWS (N : ℕ) : List (ℕ × ℕ × ℕ × ℕ × PrimCert) → Bool
    | [] => true
    | (q, e, a, inv, sub) :: rest =>
        Nat.blt 0 e && Nat.blt q N && ((N - 1) % (q ^ e) == 0) &&
        checkPrimCert q sub &&
        (powMod a (N - 1) N == 1) &&
        (let r := powMod a ((N - 1) / q) N
         Nat.blt 0 r && (((r - 1) * inv) % N == 1)) &&
        checkWS N rest
end

def formulaVal (p B : ℕ) : ℕ :=
  let d := if Nat.blt p (B * B) then B * B - p else p - B * B
  d * d + B

def checkEntry (x : ℕ × ℕ × PrimCert × PrimCert) : Bool :=
  let p := x.1
  let B := x.2.1
  let c1 := x.2.2.1
  let c2 := x.2.2.2
  Nat.blt p 79560 && isPrimeSmall p && isPrimeSmall (p + 2) &&
  Nat.blt 0 B &&
  checkPrimCert (formulaVal p B) c1 &&
  checkPrimCert (formulaVal p B + 2) c2

def hasSmallDiv (n : ℕ) : Bool :=
  sievePrimes6.any fun d => Nat.blt d n && (n % d == 0)

def checkSieveWalk : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | k, fuel + 1, [] =>
      let p := 6 * k + 5
      (hasSmallDiv p || hasSmallDiv (p + 2)) && checkSieveWalk (k + 1) fuel []
  | k, fuel + 1, q :: qs =>
      let p := 6 * k + 5
      if p == q then checkSieveWalk (k + 1) fuel qs
      else (hasSmallDiv p || hasSmallDiv (p + 2)) && checkSieveWalk (k + 1) fuel (q :: qs)

-- === DATA: 20 SELF-CONTAINED CHUNKS ===

def chunk0 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (5,2,PrimCert.small,PrimCert.small),
  (11,4,PrimCert.small,PrimCert.small),
  (17,4,PrimCert.small,PrimCert.small),
  (29,412,(PrimCert.pock 98641033 [(5077,1,2,3545255978,PrimCert.small),(19429,1,2,7445853252,PrimCert.small)]),(PrimCert.pock 28803181638 [(2,1,3,14401590819,PrimCert.small),(3,1,5,1529417940,PrimCert.small),(7,1,2,8868204963,PrimCert.small),(11,1,2,9793669827,PrimCert.small),(62344549,1,2,6926473649,(PrimCert.pock 13021 [(29,1,2,50275609,PrimCert.small),(449,1,2,48032541,PrimCert.small)]))])),
  (41,7,PrimCert.small,PrimCert.small),
  (59,7,PrimCert.small,PrimCert.small),
  (71,133,(PrimCert.pock 5542751 [(547,1,2,147985066,PrimCert.small),(10133,1,2,303940001,PrimCert.small)]),(PrimCert.pock 234083 [(234083,1,2,177630226,PrimCert.small)])),
  (101,10,PrimCert.small,PrimCert.small),
  (107,10,PrimCert.small,PrimCert.small),
  (137,316,(PrimCert.pock 9943879276 [(2,2,2,4971939638,PrimCert.small),(2485969819,1,2,4640476996,(PrimCert.pock 414328303 [(15193,1,2,1089879719,PrimCert.small),(27271,1,2,1405764760,PrimCert.small)]))]),(PrimCert.pock 44792249 [(569,1,2,3968648793,PrimCert.small),(78721,1,2,8490452587,PrimCert.small)])),
  (149,7,PrimCert.small,PrimCert.small),
  (179,25,PrimCert.small,PrimCert.small),
  (191,16,PrimCert.small,PrimCert.small),
  (197,10,PrimCert.small,PrimCert.small),
  (227,16,PrimCert.small,PrimCert.small),
  (239,7,PrimCert.small,PrimCert.small),
  (269,10,PrimCert.small,PrimCert.small),
  (281,16,PrimCert.small,PrimCert.small),
  (311,10,PrimCert.small,PrimCert.small),
  (347,7,PrimCert.small,PrimCert.small),
  (419,25,PrimCert.small,PrimCert.small),
  (431,7,PrimCert.small,PrimCert.small),
  (461,7,PrimCert.small,PrimCert.small),
  (521,7,PrimCert.small,PrimCert.small),
  (569,3895,(PrimCert.pock 46809041 [(17,2,2,122211477876685,PrimCert.small),(161969,1,2,203464535756246,PrimCert.small)]),(PrimCert.pock 84080357 [(4783,1,2,189916778700274,PrimCert.small),(17579,1,2,4244498310198,PrimCert.small)])),
  (599,55,(PrimCert.pock 84079 [(83,1,2,1244231,PrimCert.small),(1013,1,2,1110024,PrimCert.small)]),(PrimCert.pock 163487 [(163487,1,2,3815344,PrimCert.small)])),
  (617,28,PrimCert.small,PrimCert.small),
  (641,25,PrimCert.small,PrimCert.small),
  (659,2155,(PrimCert.pock 10559405 [(5,1,2,17883207384542,PrimCert.small),(61,1,2,6328490425976,PrimCert.small),(89,1,2,4671142709353,PrimCert.small),(389,1,2,3566658352882,PrimCert.small)]),(PrimCert.pock 398566397 [(2579,1,2,7982995591164,PrimCert.small),(154543,1,2,9624354535593,PrimCert.small)])),
  (809,37,(PrimCert.pock 881 [(881,1,2,189791,PrimCert.small)]),(PrimCert.pock 4021 [(4021,1,2,248052,PrimCert.small)])),
  (821,148,(PrimCert.pock 30859 [(30859,1,2,137341579,PrimCert.small)]),(PrimCert.pock 6734743 [(1091,1,2,53419857,PrimCert.small),(6173,1,2,355831342,PrimCert.small)])),
  (827,28,PrimCert.small,PrimCert.small),
  (857,40,(PrimCert.pock 69011 [(69011,1,2,197020,PrimCert.small)]),(PrimCert.pock 2629 [(11,1,2,159020,PrimCert.small),(239,1,2,66173,PrimCert.small)])),
  (881,28,PrimCert.small,PrimCert.small),
  (1019,67,(PrimCert.pock 122867 [(122867,1,2,2198672,PrimCert.small)]),(PrimCert.pock 12040968 [(2,3,7,6020484,PrimCert.small),(3,1,2,3026386,PrimCert.small),(501707,1,2,5102871,(PrimCert.pock 501706 [(2,1,2,250853,PrimCert.small),(250853,1,2,167236,(PrimCert.pock 8959 [(17,2,2,4496,PrimCert.small),(31,1,2,186981,PrimCert.small)]))]))])),
  (1031,31,PrimCert.small,PrimCert.small),
  (1049,817,(PrimCert.pock 124479337 [(2111,1,2,167585713112,PrimCert.small),(58967,1,2,85294457156,PrimCert.small)]),(PrimCert.pock 91727029 [(29,3,2,390426147383,PrimCert.small),(3761,1,2,344509298647,PrimCert.small)])),
  (1061,70,(PrimCert.pock 21997 [(21997,1,2,9744583,PrimCert.small)]),(PrimCert.pock 14281 [(14281,1,2,10405384,PrimCert.small)])),
  (1091,34,PrimCert.small,PrimCert.small),
  (1151,34,PrimCert.small,PrimCert.small),
  (1229,445,(PrimCert.pock 236641 [(236641,1,2,17695742847,PrimCert.small)]),(PrimCert.pock 38728666062 [(2,1,3,19364333031,PrimCert.small),(3,2,2,10342004447,PrimCert.small),(4229,1,2,25950581442,PrimCert.small),(508771,1,2,36858262496,(PrimCert.pock 5653 [(5653,1,2,41989,PrimCert.small)]))])),
  (1277,1582,(PrimCert.pock 19602259 [(379,1,2,5087820242886,PrimCert.small),(51721,1,2,462773059722,PrimCert.small)]),(PrimCert.pock 1589745197 [(29837,1,2,782573360567,PrimCert.small),(53281,1,2,4857709071420,PrimCert.small)])),
  (1289,2407,(PrimCert.pock 29775803 [(617,1,2,7787628723200,PrimCert.small),(48259,1,2,18943017501390,PrimCert.small)]),(PrimCert.pock 6523048 [(2,3,13,16775717186004,PrimCert.small),(7,1,2,5289196160418,PrimCert.small),(116483,1,2,16551269311533,PrimCert.small)])),
  (1301,34,PrimCert.small,PrimCert.small),
  (1319,1687,(PrimCert.pock 8092033624186 [(2,1,2,4046016812093,PrimCert.small),(71,1,2,4828676526140,PrimCert.small),(56986152283,1,2,4299874785328,(PrimCert.pock 32638117 [(2999,1,2,33750650229,PrimCert.small),(10883,1,2,17936955022,PrimCert.small)]))]),(PrimCert.pock 8092033624188 [(2,2,2,4046016812094,PrimCert.small),(3,3,5,4079146147283,PrimCert.small),(229,1,2,743074441386,PrimCert.small),(327188809,1,2,2462325494859,(PrimCert.pock 870183 [(3,5,5,144711653,PrimCert.small),(3581,1,2,103862359,PrimCert.small)]))])),
  (1427,13,(PrimCert.pock 98911 [(98911,1,2,72977,PrimCert.small)]),(PrimCert.pock 9769 [(9769,1,2,1446806,PrimCert.small)])),
  (1451,37,PrimCert.small,PrimCert.small),
  (1481,43,PrimCert.small,PrimCert.small),
  (1487,7,(PrimCert.pock 41357 [(41357,1,2,339027,PrimCert.small)]),(PrimCert.pock 172321 [(172321,1,2,1678016,PrimCert.small)])),
  (1607,58,(PrimCert.pock 6101 [(6101,1,2,1337841,PrimCert.small)]),(PrimCert.pock 2957 [(2957,1,2,1234467,PrimCert.small)])),
  (1619,22,(PrimCert.pock 1288246 [(2,1,5,644123,PrimCert.small),(644123,1,2,429416,(PrimCert.pock 322061 [(443,1,2,513359,PrimCert.small),(727,1,2,54942,PrimCert.small)]))]),(PrimCert.pock 4129 [(4129,1,2,625498,PrimCert.small)])),
  (1667,31,(PrimCert.pock 249233 [(249233,1,2,166156,PrimCert.small)]),(PrimCert.pock 41539 [(41539,1,2,379299,PrimCert.small)])),
  (1697,520,(PrimCert.pock 72201302728 [(2,3,3,36100651364,PrimCert.small),(67,1,2,34038806507,PrimCert.small),(134703923,1,2,46176308251,(PrimCert.pock 118369 [(118369,1,2,64789474,PrimCert.small)]))]),(PrimCert.pock 802236697 [(7757,1,2,18320316785,PrimCert.small),(103421,1,2,51379678291,PrimCert.small)])),
  (1721,70,(PrimCert.pock 144373 [(59,1,2,698625,PrimCert.small),(2447,1,2,7543073,PrimCert.small)]),(PrimCert.pock 13159 [(13159,1,2,2038824,PrimCert.small)])),
  (1787,46,PrimCert.small,PrimCert.small),
  (1871,31,(PrimCert.pock 82813 [(82813,1,2,794941,PrimCert.small)]),(PrimCert.pock 69011 [(69011,1,2,223060,PrimCert.small)])),
  (1877,43,PrimCert.small,PrimCert.small),
  (1931,19,(PrimCert.pock 16883 [(16883,1,2,1315462,PrimCert.small)]),(PrimCert.pock 6847 [(41,1,2,1403781,PrimCert.small),(167,1,2,714965,PrimCert.small)])),
  (1949,55,(PrimCert.pock 115783 [(115783,1,2,581745,PrimCert.small)]),(PrimCert.pock 1237 [(1237,1,2,135854,PrimCert.small)])),
  (1997,58,(PrimCert.pock 84943 [(173,1,2,694706,PrimCert.small),(491,1,2,1175838,PrimCert.small)]),(PrimCert.pock 22247 [(22247,1,2,1083740,PrimCert.small)])),
  (2027,43,PrimCert.small,PrimCert.small),
  (2081,52,(PrimCert.pock 1493 [(1493,1,2,103912,PrimCert.small)]),(PrimCert.pock 2087 [(2087,1,2,3789,PrimCert.small)])),
  (2087,973,(PrimCert.pock 892348509136 [(2,4,3,446174254568,PrimCert.small),(7,3,2,353680325437,PrimCert.small),(162599947,1,2,352438013545,(PrimCert.pock 162599946 [(2,1,2,81299973,PrimCert.small),(3,1,2,120435658,PrimCert.small),(27099991,1,2,129047577,(PrimCert.pock 301111 [(71,1,2,25131792,PrimCert.small),(4241,1,2,4351834,PrimCert.small)]))]))]),(PrimCert.pock 892348509138 [(2,1,2,446174254569,PrimCert.small),(3,1,2,155280156380,PrimCert.small),(37,1,2,881847467860,PrimCert.small),(4019587879,1,2,28660753491,(PrimCert.pock 121123 [(121123,1,2,2643377940,PrimCert.small)]))])),
  (2111,46,PrimCert.small,PrimCert.small),
  (2129,37,(PrimCert.pock 144409 [(144409,1,2,269564,PrimCert.small)]),(PrimCert.pock 15201 [(3,3,2,347595,PrimCert.small),(563,1,2,342847,PrimCert.small)])),
  (2141,55,(PrimCert.pock 2521 [(2521,1,2,302070,PrimCert.small)]),(PrimCert.pock 32563 [(32563,1,2,188104,PrimCert.small)])),
  (2237,43,PrimCert.small,PrimCert.small),
  (2267,55,(PrimCert.pock 26119 [(26119,1,2,308113,PrimCert.small)]),(PrimCert.pock 9577 [(61,1,2,33525,PrimCert.small),(157,1,2,195685,PrimCert.small)])),
  (2309,55,(PrimCert.pock 4661 [(59,1,2,498129,PrimCert.small),(79,1,2,334004,PrimCert.small)]),(PrimCert.pock 7121 [(7121,1,2,425668,PrimCert.small)])),
  (2339,52,PrimCert.small,PrimCert.small),
  (2381,52,PrimCert.small,PrimCert.small),
  (2549,115,(PrimCert.pock 265063 [(73,1,2,96657530,PrimCert.small),(3631,1,2,23024722,PrimCert.small)]),(PrimCert.pock 120229 [(251,1,2,9052105,PrimCert.small),(479,1,2,60049392,PrimCert.small)])),
  (2591,52,PrimCert.small,PrimCert.small),
  (2657,592,(PrimCert.pock 1293517 [(607,1,2,81824636800,PrimCert.small),(2131,1,2,80139810952,PrimCert.small)]),(PrimCert.pock 128417951 [(4507,1,2,84277587404,PrimCert.small),(28493,1,2,27839134639,PrimCert.small)])),
  (2687,61,(PrimCert.pock 33413 [(33413,1,2,827243,PrimCert.small)]),(PrimCert.pock 59401 [(191,1,2,830024,PrimCert.small),(311,1,2,1012820,PrimCert.small)])),
  (2711,52,PrimCert.small,PrimCert.small),
  (2729,142,(PrimCert.pock 258047 [(83,1,2,73975120,PrimCert.small),(3109,1,2,156086157,PrimCert.small)]),(PrimCert.pock 164491 [(103,1,2,26939478,PrimCert.small),(1597,1,2,73873317,PrimCert.small)])),
  (2789,250,(PrimCert.pock 18765283 [(1187,1,2,204744595,PrimCert.small),(15809,1,2,3320728388,PrimCert.small)]),(PrimCert.pock 42445283 [(3803,1,2,2177609860,PrimCert.small),(11161,1,2,387963276,PrimCert.small)])),
  (2801,52,PrimCert.small,PrimCert.small),
  (2969,637,(PrimCert.pock 162247840636 [(2,2,2,81123920318,PrimCert.small),(7,1,3,89874369119,PrimCert.small),(53,1,2,108317966231,PrimCert.small),(109331429,1,2,126604168483,(PrimCert.pock 87887 [(87887,1,2,74402385,PrimCert.small)]))]),(PrimCert.pock 56218933 [(373,1,2,130736160904,PrimCert.small),(150721,1,2,87727971145,PrimCert.small)])),
  (2999,3682,(PrimCert.pock 1963472891 [(23623,1,2,118281115045402,PrimCert.small),(83117,1,2,159462762778175,PrimCert.small)]),(PrimCert.pock 183714304519308 [(2,2,2,91857152259654,PrimCert.small),(3,1,2,170991025387657,PrimCert.small),(42689,1,2,18157604296085,PrimCert.small),(358629281,1,2,169781654939929,(PrimCert.pock 131849 [(131849,1,2,343054796,PrimCert.small)]))])),
  (3119,130,(PrimCert.pock 208699 [(208699,1,2,49191509,PrimCert.small)]),(PrimCert.pock 22073 [(22073,1,2,130065077,PrimCert.small)])),
  (3167,100,(PrimCert.pock 248351 [(248351,1,2,7929095,PrimCert.small)]),(PrimCert.pock 91549 [(83,1,2,34528966,PrimCert.small),(1103,1,2,18692935,PrimCert.small)])),
  (3251,55,PrimCert.small,PrimCert.small),
  (3257,193,(PrimCert.pock 5476096 [(2,8,3,577728128,PrimCert.small),(21391,1,2,1064635313,PrimCert.small)]),(PrimCert.pock 111509 [(111509,1,2,1139396608,PrimCert.small)])),
  (3299,37,(PrimCert.pock 465617 [(281,1,2,210937,PrimCert.small),(1657,1,2,2124634,PrimCert.small)]),(PrimCert.pock 29563 [(17,1,2,3515395,PrimCert.small),(37,1,2,3626387,PrimCert.small),(47,1,2,2532769,PrimCert.small)])),
  (3329,130,(PrimCert.pock 202387 [(202387,1,2,148266261,PrimCert.small)]),(PrimCert.pock 25037 [(25037,1,2,3174238,PrimCert.small)])),
  (3359,67,(PrimCert.pock 2053 [(2053,1,2,210108,PrimCert.small)]),(PrimCert.pock 7601 [(11,1,2,814711,PrimCert.small),(691,1,2,358239,PrimCert.small)])),
  (3371,58,PrimCert.small,PrimCert.small),
  (3389,175,(PrimCert.pock 119069 [(119069,1,2,19993351,PrimCert.small)]),(PrimCert.pock 141376 [(2,6,5,370899936,PrimCert.small),(47,2,2,619037626,PrimCert.small)])),
  (3461,10,(PrimCert.pock 66449 [(66449,1,2,2124404,PrimCert.small)]),(PrimCert.pock 313787 [(179,1,2,2122193,PrimCert.small),(1753,1,2,4981591,PrimCert.small)])),
  (3467,61,PrimCert.small,PrimCert.small),
  (3527,121,(PrimCert.pock 1816487 [(251,1,2,3154103,PrimCert.small),(7237,1,2,85594317,PrimCert.small)]),(PrimCert.pock 21467 [(21467,1,2,76662944,PrimCert.small)])),
  (3539,1630,(PrimCert.pock 20115213137 [(111577,1,2,820806986244,PrimCert.small),(180281,1,2,4956857560194,PrimCert.small)]),(PrimCert.pock 324498737 [(17,3,2,4972567551092,PrimCert.small),(257,2,2,5198279480744,PrimCert.small)])),
  (3557,58,PrimCert.small,PrimCert.small),
  (3581,58,PrimCert.small,PrimCert.small),
  (3671,58,PrimCert.small,PrimCert.small),
  (3767,97,(PrimCert.pock 20147 [(20147,1,2,24180799,PrimCert.small)]),(PrimCert.pock 9457 [(7,2,2,18250977,PrimCert.small),(193,1,2,446711,PrimCert.small)])),
  (3821,301,(PrimCert.pock 827557 [(733,1,2,6836818487,PrimCert.small),(1129,1,2,7324972621,PrimCert.small)]),(PrimCert.pock 138581 [(138581,1,2,2138103967,PrimCert.small)])),
  (3851,64,PrimCert.small,PrimCert.small),
  (3917,2395,(PrimCert.pock 9517171 [(47,1,2,10796828021515,PrimCert.small),(202493,1,2,13961202476943,PrimCert.small)]),(PrimCert.pock 813696437 [(17989,1,2,15112457821187,PrimCert.small),(45233,1,2,31476697986274,PrimCert.small)])),
  (3929,232,(PrimCert.pock 2489511256 [(2,3,3,1244755628,PrimCert.small),(37,1,2,913938219,PrimCert.small),(8410511,1,2,361892145,(PrimCert.pock 12553 [(12553,1,2,5965693,PrimCert.small)]))]),(PrimCert.pock 10638937 [(1361,1,2,1906451226,PrimCert.small),(7817,1,2,1159673584,PrimCert.small)]))
]

def chunk1 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (4001,58,(PrimCert.pock 6997 [(6997,1,2,16319,PrimCert.small)]),(PrimCert.pock 11273 [(11273,1,2,178137,PrimCert.small)])),
  (4019,22,(PrimCert.pock 892589 [(373,1,2,9572980,PrimCert.small),(2393,1,2,8952362,PrimCert.small)]),(PrimCert.pock 57853 [(57853,1,2,1012405,PrimCert.small)])),
  (4049,1540,(PrimCert.pock 5120995 [(5,1,2,2387788813616,PrimCert.small),(11,1,2,1850234616636,PrimCert.small),(17,1,2,2025894071681,PrimCert.small),(5477,1,2,5405803148548,PrimCert.small)]),(PrimCert.pock 5605297739142 [(2,1,3,2802648869571,PrimCert.small),(3,1,2,417522981220,PrimCert.small),(23,1,2,1810228883880,PrimCert.small),(40618099559,1,2,912380103016,(PrimCert.pock 1194649987 [(24469,1,2,1212654209,PrimCert.small),(48823,1,2,18715090750,PrimCert.small)]))])),
  (4091,13,(PrimCert.pock 50599 [(50599,1,2,10629484,PrimCert.small)]),(PrimCert.pock 8461 [(8461,1,2,11591063,PrimCert.small)])),
  (4127,67,PrimCert.small,PrimCert.small),
  (4157,880,(PrimCert.pock 593274279928 [(2,3,3,296637139964,PrimCert.small),(11,1,2,112258123213,PrimCert.small),(6741753181,1,2,416379310484,(PrimCert.pock 113383 [(113383,1,2,1084242683,PrimCert.small)]))]),(PrimCert.pock 14573183 [(97,1,2,70929172849,PrimCert.small),(150239,1,2,11875457006,PrimCert.small)])),
  (4217,136,(PrimCert.pock 48361 [(137,1,2,182469030,PrimCert.small),(353,1,2,95741012,PrimCert.small)]),(PrimCert.pock 169063 [(169063,1,2,43862362,PrimCert.small)])),
  (4229,55,(PrimCert.pock 144967 [(144967,1,2,851664,PrimCert.small)]),(PrimCert.pock 8629 [(8629,1,2,1373982,PrimCert.small)])),
  (4241,61,(PrimCert.pock 13523 [(13523,1,2,64524,PrimCert.small)]),(PrimCert.pock 45077 [(45077,1,2,201774,PrimCert.small)])),
  (4259,52,(PrimCert.pock 1907 [(1907,1,2,1510707,PrimCert.small)]),(PrimCert.pock 31001 [(29,1,2,834679,PrimCert.small),(1069,1,2,710385,PrimCert.small)])),
  (4271,10,(PrimCert.pock 12625 [(5,3,2,1031937,PrimCert.small),(101,1,2,8304220,PrimCert.small)]),(PrimCert.pock 483257 [(37,2,2,9633100,PrimCert.small),(353,1,2,15011643,PrimCert.small)])),
  (4337,37,(PrimCert.pock 33881 [(17,1,2,3849511,PrimCert.small),(1993,1,2,45,PrimCert.small)]),(PrimCert.pock 6143 [(6143,1,2,4757608,PrimCert.small)])),
  (4421,58,(PrimCert.pock 6277 [(6277,1,2,1062542,PrimCert.small)]),(PrimCert.pock 5477 [(5477,1,2,947930,PrimCert.small)])),
  (4481,70,PrimCert.small,PrimCert.small),
  (4517,16,(PrimCert.pock 7853 [(7853,1,2,3560003,PrimCert.small)]),(PrimCert.pock 39299 [(13,1,2,2429244,PrimCert.small),(3023,1,2,2960016,PrimCert.small)])),
  (4547,58,(PrimCert.pock 8431 [(8431,1,2,121190,PrimCert.small)]),(PrimCert.pock 116629 [(223,1,2,1066656,PrimCert.small),(523,1,2,906548,PrimCert.small)])),
  (4637,52,(PrimCert.pock 9833 [(9833,1,2,302778,PrimCert.small)]),(PrimCert.pock 7883 [(7883,1,2,1330427,PrimCert.small)])),
  (4649,217,(PrimCert.pock 94321 [(94321,1,2,1029298306,PrimCert.small)]),(PrimCert.pock 62501 [(62501,1,2,1753577521,PrimCert.small)])),
  (4721,118,(PrimCert.pock 42221 [(42221,1,2,4998295,PrimCert.small)]),(PrimCert.pock 98027 [(61,1,2,29593615,PrimCert.small),(1607,1,2,24631889,PrimCert.small)])),
  (4787,2896,(PrimCert.pock 32608321 [(457,1,2,30376733789355,PrimCert.small),(71353,1,2,14536887903906,PrimCert.small)]),(PrimCert.pock 20682037 [(23,1,2,9838057536081,PrimCert.small),(59,1,2,25082910764680,PrimCert.small),(15241,1,2,44574791515934,PrimCert.small)])),
  (4799,70,PrimCert.small,PrimCert.small),
  (4931,70,PrimCert.small,PrimCert.small),
  (4967,88,(PrimCert.pock 19673 [(103,1,3,1818668,PrimCert.small),(191,1,2,6169518,PrimCert.small)]),(PrimCert.pock 24251 [(24251,1,2,1809883,PrimCert.small)])),
  (5009,280,(PrimCert.pock 98939 [(98939,1,2,703047397,PrimCert.small)]),(PrimCert.pock 5645953 [(593,1,2,2220277235,PrimCert.small),(9521,1,2,1126926811,PrimCert.small)])),
  (5021,262,(PrimCert.pock 73907 [(73907,1,2,2882820153,PrimCert.small)]),(PrimCert.pock 111919 [(111919,1,2,3220225086,PrimCert.small)])),
  (5099,475,(PrimCert.pock 9630043 [(947,1,2,3777070685,PrimCert.small),(10169,1,2,21633493616,PrimCert.small)]),(PrimCert.pock 1118279 [(457,1,2,10469502402,PrimCert.small),(2447,1,2,33537202635,PrimCert.small)])),
  (5231,73,PrimCert.small,PrimCert.small),
  (5279,577,(PrimCert.pock 107354523076 [(2,2,2,53677261538,PrimCert.small),(229,1,2,29044513269,PrimCert.small),(117199261,1,2,35200100860,(PrimCert.pock 28309 [(28309,1,2,26045021,PrimCert.small)]))]),(PrimCert.pock 107354523078 [(2,1,3,53677261539,PrimCert.small),(3,2,5,54198328846,PrimCert.small),(11,1,2,32523501799,PrimCert.small),(163,1,2,35562340728,PrimCert.small),(3326347,1,2,5107590454,(PrimCert.pock 20533 [(20533,1,2,523019,PrimCert.small)]))])),
  (5417,28,(PrimCert.pock 58969 [(109,1,2,12258203,PrimCert.small),(541,1,2,12948144,PrimCert.small)]),(PrimCert.pock 17117 [(17117,1,2,10058799,PrimCert.small)])),
  (5441,82,(PrimCert.pock 164617 [(164617,1,2,1435371,PrimCert.small)]),(PrimCert.pock 4157 [(4157,1,2,344978,PrimCert.small)])),
  (5477,181,(PrimCert.pock 130783 [(130783,1,2,697085319,PrimCert.small)]),(PrimCert.pock 33871 [(33871,1,2,717789261,PrimCert.small)])),
  (5501,1582,(PrimCert.pock 57736531 [(3631,1,2,2085564014883,PrimCert.small),(15901,1,2,2589666426395,PrimCert.small)]),(PrimCert.pock 2769568 [(2,5,5,3118061356656,PrimCert.small),(23,1,2,1476491112166,PrimCert.small),(53,1,2,1073606552376,PrimCert.small),(71,1,2,1440029078346,PrimCert.small)])),
  (5519,1147,(PrimCert.pock 7586417 [(947,1,2,482082671677,PrimCert.small),(8011,1,2,377780030535,PrimCert.small)]),(PrimCert.pock 483202649 [(9241,1,2,783260461669,PrimCert.small),(52289,1,2,43202891177,PrimCert.small)])),
  (5639,37,(PrimCert.pock 18232936 [(2,3,3,9116468,PrimCert.small),(2279117,1,2,500512,(PrimCert.pock 3539 [(3539,1,2,914199,PrimCert.small)]))]),(PrimCert.pock 314361 [(3,4,2,7109110,PrimCert.small),(3881,1,2,6065922,PrimCert.small)])),
  (5651,58,(PrimCert.pock 2371 [(2371,1,2,168895,PrimCert.small)]),(PrimCert.pock 62267 [(71,1,2,1083391,PrimCert.small),(877,1,2,868499,PrimCert.small)])),
  (5657,157,(PrimCert.pock 121039 [(121039,1,2,56562005,PrimCert.small)]),(PrimCert.pock 646409 [(373,1,2,52996884,PrimCert.small),(1733,1,2,249320580,PrimCert.small)])),
  (5741,76,PrimCert.small,PrimCert.small),
  (5849,70,(PrimCert.pock 90067 [(90067,1,2,537057,PrimCert.small)]),(PrimCert.pock 4691 [(4691,1,2,706725,PrimCert.small)])),
  (5867,433,(PrimCert.pock 29140063 [(2683,1,2,15249595747,PrimCert.small),(10861,1,2,30008558712,PrimCert.small)]),(PrimCert.pock 290779 [(101,1,2,1387646061,PrimCert.small),(2879,1,2,19428741041,PrimCert.small)])),
  (5879,160,(PrimCert.pock 194459 [(163,1,2,381380932,PrimCert.small),(1193,1,2,19377500,PrimCert.small)]),(PrimCert.pock 190087 [(433,1,2,42251440,PrimCert.small),(439,1,2,73448504,PrimCert.small)])),
  (6089,3490,(PrimCert.pock 21303370 [(2,1,2,74103271915805,PrimCert.small),(5,1,2,43854869694051,PrimCert.small),(11,1,2,40729378521529,PrimCert.small),(19,1,2,139780294365184,PrimCert.small),(10193,1,2,32175014725469,PrimCert.small)]),(PrimCert.pock 17985681 [(3,2,2,5610319884408,PrimCert.small),(7,1,2,17899708771328,PrimCert.small),(67,1,2,24427899685547,PrimCert.small),(4261,1,2,112688113006592,PrimCert.small)])),
  (6131,82,(PrimCert.pock 2069 [(2069,1,2,251166,PrimCert.small)]),(PrimCert.pock 29311 [(29311,1,2,258367,PrimCert.small)])),
  (6197,73,(PrimCert.pock 971 [(971,1,2,22655,PrimCert.small)]),(PrimCert.pock 1021 [(1021,1,2,309739,PrimCert.small)])),
  (6269,175,(PrimCert.pock 1005449 [(263,1,2,393936899,PrimCert.small),(3823,1,2,70690205,PrimCert.small)]),(PrimCert.pock 1029887 [(383,1,2,572477500,PrimCert.small),(2689,1,2,313657560,PrimCert.small)])),
  (6299,910,(PrimCert.pock 5380901 [(1979,1,2,331068164250,PrimCert.small),(2719,1,2,231932351898,PrimCert.small)]),(PrimCert.pock 1627872 [(2,5,5,337678442256,PrimCert.small),(3,1,2,293894511488,PrimCert.small),(31,1,2,39167629650,PrimCert.small),(547,1,2,544516826840,PrimCert.small)])),
  (6359,160,(PrimCert.pock 107621 [(107621,1,2,225981291,PrimCert.small)]),(PrimCert.pock 109987 [(109987,1,2,108441811,PrimCert.small)])),
  (6449,82,PrimCert.small,PrimCert.small),
  (6551,82,PrimCert.small,PrimCert.small),
  (6569,82,PrimCert.small,PrimCert.small),
  (6659,655,(PrimCert.pock 26745583 [(449,1,2,175769806392,PrimCert.small),(59567,1,2,63480739844,PrimCert.small)]),(PrimCert.pock 487068 [(2,2,2,89196519306,PrimCert.small),(3,1,2,82187069645,PrimCert.small),(37,1,2,170383311587,PrimCert.small),(1097,1,2,84720017149,PrimCert.small)])),
  (6689,130,(PrimCert.pock 42557 [(42557,1,2,21237347,PrimCert.small)]),(PrimCert.pock 81203 [(81203,1,2,71558634,PrimCert.small)])),
  (6701,73,(PrimCert.pock 235307 [(235307,1,2,1601934,PrimCert.small)]),(PrimCert.pock 4547 [(4547,1,2,996375,PrimCert.small)])),
  (6761,82,PrimCert.small,PrimCert.small),
  (6779,10,(PrimCert.pock 24113 [(24113,1,2,9265740,PrimCert.small)]),(PrimCert.pock 161627 [(161627,1,2,28927093,PrimCert.small)])),
  (6791,79,(PrimCert.pock 151289 [(151289,1,2,100860,PrimCert.small)]),(PrimCert.pock 1681 [(41,2,2,42243,PrimCert.small)])),
  (6827,148,(PrimCert.pock 230077 [(230077,1,2,109590331,PrimCert.small)]),(PrimCert.pock 22511 [(22511,1,2,110370396,PrimCert.small)])),
  (6869,112,(PrimCert.pock 32205736 [(2,3,3,16102868,PrimCert.small),(4025717,1,2,16039720,(PrimCert.pock 4211 [(4211,1,2,306500,PrimCert.small)]))]),(PrimCert.pock 32205738 [(2,1,2,16102869,PrimCert.small),(3,1,2,7836624,PrimCert.small),(5367623,1,2,14824864,(PrimCert.pock 206447 [(206447,1,2,2123049,PrimCert.small)]))])),
  (6947,91,(PrimCert.pock 1973 [(1973,1,2,367257,PrimCert.small)]),(PrimCert.pock 1984 [(2,6,19,889824,PrimCert.small),(31,1,2,1453346,PrimCert.small)])),
  (6959,85,PrimCert.small,PrimCert.small),
  (7127,13,(PrimCert.pock 19273 [(19273,1,2,22164541,PrimCert.small)]),(PrimCert.pock 1152709 [(1021,1,2,27548293,PrimCert.small),(1129,1,2,8333715,PrimCert.small)])),
  (7211,85,PrimCert.small,PrimCert.small),
  (7307,58,(PrimCert.pock 8647 [(8647,1,2,9307710,PrimCert.small)]),(PrimCert.pock 26441 [(137,1,2,5290577,PrimCert.small),(193,1,2,6387697,PrimCert.small)])),
  (7331,43,(PrimCert.pock 23011 [(23011,1,2,15424443,PrimCert.small)]),(PrimCert.pock 208697 [(208697,1,2,29654282,PrimCert.small)])),
  (7349,160,(PrimCert.pock 225067 [(225067,1,2,72152741,PrimCert.small)]),(PrimCert.pock 19337 [(61,1,2,5996358,PrimCert.small),(317,1,2,46917858,PrimCert.small)])),
  (7457,58,(PrimCert.pock 18329 [(18329,1,2,9612613,PrimCert.small)]),(PrimCert.pock 9497 [(9497,1,2,5399888,PrimCert.small)])),
  (7487,97,(PrimCert.pock 26387 [(26387,1,2,3595739,PrimCert.small)]),(PrimCert.pock 15017 [(15017,1,2,3251526,PrimCert.small)])),
  (7547,232,(PrimCert.pock 5562496 [(2,7,3,1070780480,PrimCert.small),(43457,1,2,1334812220,PrimCert.small)]),(PrimCert.pock 3215557 [(103,1,2,383897997,PrimCert.small),(31219,1,2,1407633706,PrimCert.small)])),
  (7559,55,(PrimCert.pock 21193 [(21193,1,2,10556726,PrimCert.small)]),(PrimCert.pock 131777 [(131777,1,2,6704303,PrimCert.small)])),
  (7589,727,(PrimCert.pock 271378484326 [(2,1,5,135689242163,PrimCert.small),(197,1,2,239076296339,PrimCert.small),(971,1,2,134193961837,PrimCert.small),(709349,1,2,133441812613,(PrimCert.pock 177337 [(177337,1,2,47290,PrimCert.small)]))]),(PrimCert.pock 70232527 [(353,1,2,61770496401,PrimCert.small),(198959,1,2,158813957194,PrimCert.small)])),
  (7757,556,(PrimCert.pock 90829302196 [(2,2,2,45414651098,PrimCert.small),(22707325549,1,2,42387007692,(PrimCert.pock 630759043 [(7829,1,2,15297212521,PrimCert.small),(80567,1,2,22536859050,PrimCert.small)]))]),(PrimCert.pock 90829302198 [(2,1,3,45414651099,PrimCert.small),(3,1,2,14402835059,PrimCert.small),(1861,1,2,49573745761,PrimCert.small),(8134453,1,2,63542165468,(PrimCert.pock 75319 [(109,1,2,4965781,PrimCert.small),(691,1,2,5930713,PrimCert.small)]))])),
  (7877,91,PrimCert.small,PrimCert.small),
  (7949,67,(PrimCert.pock 11971666 [(2,1,2,5985833,PrimCert.small),(7,1,2,5082195,PrimCert.small),(855119,1,2,5807899,(PrimCert.pock 38869 [(47,1,2,325798,PrimCert.small),(827,1,2,39220,PrimCert.small)]))]),(PrimCert.pock 997639 [(419,1,2,3513112,PrimCert.small),(2381,1,2,817571,PrimCert.small)]))
]

def chunk2 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (8009,85,(PrimCert.pock 4391 [(4391,1,2,430206,PrimCert.small)]),(PrimCert.pock 3533 [(3533,1,2,15391,PrimCert.small)])),
  (8087,115,(PrimCert.pock 94961 [(94961,1,2,13006263,PrimCert.small)]),(PrimCert.pock 73331 [(73331,1,2,6882759,PrimCert.small)])),
  (8219,97,(PrimCert.pock 354049 [(487,1,2,1360365,PrimCert.small),(727,1,2,1269500,PrimCert.small)]),(PrimCert.pock 4817 [(4817,1,2,1168830,PrimCert.small)])),
  (8231,91,PrimCert.small,PrimCert.small),
  (8291,91,PrimCert.small,PrimCert.small),
  (8387,196,(PrimCert.pock 1400219 [(397,1,2,111070527,PrimCert.small),(3527,1,2,766531528,PrimCert.small)]),(PrimCert.pock 192433 [(199,1,2,2081293,PrimCert.small),(967,1,2,7858551,PrimCert.small)])),
  (8429,97,(PrimCert.pock 60031 [(173,1,2,292288,PrimCert.small),(347,1,2,284136,PrimCert.small)]),(PrimCert.pock 9801 [(3,4,2,679666,PrimCert.small),(11,2,2,493165,PrimCert.small)])),
  (8537,88,(PrimCert.pock 1021 [(1021,1,2,206898,PrimCert.small)]),(PrimCert.pock 16551 [(3,3,3,436005,PrimCert.small),(613,1,2,120826,PrimCert.small)])),
  (8597,85,(PrimCert.pock 67231 [(67231,1,2,535464,PrimCert.small)]),(PrimCert.pock 62749 [(131,1,2,1508883,PrimCert.small),(479,1,2,1061517,PrimCert.small)])),
  (8627,61,(PrimCert.pock 40864 [(2,5,3,12034448,PrimCert.small),(1277,1,2,8450532,PrimCert.small)]),(PrimCert.pock 46109 [(7,2,2,3294227,PrimCert.small),(941,1,2,22286901,PrimCert.small)])),
  (8819,625,(PrimCert.pock 177775393 [(6673,1,2,122318802028,PrimCert.small),(26641,1,2,133019275138,PrimCert.small)]),(PrimCert.pock 6015343 [(19,3,2,107771966285,PrimCert.small),(877,1,2,53212499658,PrimCert.small)])),
  (8837,418,(PrimCert.pock 176711 [(176711,1,2,5114325723,PrimCert.small)]),(PrimCert.pock 25200089 [(379,1,2,3547267940,PrimCert.small),(66491,1,2,22542643524,PrimCert.small)])),
  (8861,25,(PrimCert.pock 154163 [(31,1,2,34749710,PrimCert.small),(4973,1,2,59071131,PrimCert.small)]),(PrimCert.pock 179449 [(139,1,2,45440804,PrimCert.small),(1291,1,2,43036290,PrimCert.small)])),
  (8969,40,(PrimCert.pock 271511 [(61,1,2,23919824,PrimCert.small),(4451,1,2,30480243,PrimCert.small)]),(PrimCert.pock 64187 [(64187,1,2,7962870,PrimCert.small)])),
  (8999,3625,(PrimCert.pock 28214375 [(5,4,2,154338138055644,PrimCert.small),(7,1,3,66118981159051,PrimCert.small),(6449,1,2,133439738746425,PrimCert.small)]),(PrimCert.pock 51136943 [(11,1,2,98215070044663,PrimCert.small),(13,1,2,95332587627752,PrimCert.small),(541,1,2,65640173991750,PrimCert.small),(661,1,2,68123422403753,PrimCert.small)])),
  (9011,49,(PrimCert.pock 78583 [(78583,1,2,13123482,PrimCert.small)]),(PrimCert.pock 291281 [(163,1,2,23954697,PrimCert.small),(1787,1,2,30351419,PrimCert.small)])),
  (9041,310,(PrimCert.pock 127877 [(127877,1,2,3618905278,PrimCert.small)]),(PrimCert.pock 2924101 [(113,2,2,7429175821,PrimCert.small),(229,1,2,1619514623,PrimCert.small)])),
  (9239,385,(PrimCert.pock 212603 [(433,1,2,919681692,PrimCert.small),(491,1,2,17252948818,PrimCert.small)]),(PrimCert.pock 39747137 [(4127,1,2,15291034314,PrimCert.small),(9631,1,2,8024783171,PrimCert.small)])),
  (9281,58,(PrimCert.pock 8269 [(8269,1,2,29295667,PrimCert.small)]),(PrimCert.pock 35010948 [(2,2,2,17505474,PrimCert.small),(3,1,3,6491346,PrimCert.small),(7,1,2,8346684,PrimCert.small),(416797,1,2,5579509,(PrimCert.pock 739 [(739,1,2,105892,PrimCert.small)]))])),
  (9341,97,PrimCert.small,PrimCert.small),
  (9419,97,PrimCert.small,PrimCert.small),
  (9431,22,(PrimCert.pock 46271 [(46271,1,2,67092185,PrimCert.small)]),(PrimCert.pock 18127 [(18127,1,2,32537191,PrimCert.small)])),
  (9437,97,PrimCert.small,PrimCert.small),
  (9461,97,PrimCert.small,PrimCert.small),
  (9629,112,(PrimCert.pock 3061 [(3061,1,2,6876298,PrimCert.small)]),(PrimCert.pock 8497338 [(2,1,2,4248669,PrimCert.small),(3,1,2,5108405,PrimCert.small),(1416223,1,2,674392,(PrimCert.pock 4141 [(41,1,2,386788,PrimCert.small),(101,1,2,510677,PrimCert.small)]))])),
  (9677,91,(PrimCert.pock 51287 [(51287,1,2,930099,PrimCert.small)]),(PrimCert.pock 162409 [(13,2,2,1920883,PrimCert.small),(31,2,2,605087,PrimCert.small)])),
  (9719,175,(PrimCert.pock 26863 [(26863,1,2,429414423,PrimCert.small)]),(PrimCert.pock 437061012 [(2,2,2,218530506,PrimCert.small),(3,1,2,116293850,PrimCert.small),(36421751,1,2,276218291,(PrimCert.pock 145687 [(145687,1,2,18363375,PrimCert.small)]))])),
  (9767,112,(PrimCert.pock 48199 [(157,1,2,6326243,PrimCert.small),(307,1,2,1433272,PrimCert.small)]),(PrimCert.pock 1285307 [(521,1,2,6140838,PrimCert.small),(2467,1,2,4300245,PrimCert.small)])),
  (9857,100,PrimCert.small,PrimCert.small),
  (9929,52,(PrimCert.pock 69787 [(19,1,2,9395934,PrimCert.small),(3673,1,2,10271720,PrimCert.small)]),(PrimCert.pock 52200678 [(2,1,3,26100339,PrimCert.small),(3,1,3,24773698,PrimCert.small),(8700113,1,2,24028884,(PrimCert.pock 6883 [(6883,1,2,4444515,PrimCert.small)]))])),
  (10007,100,PrimCert.small,PrimCert.small),
  (10037,1201,(PrimCert.pock 2278336 [(2,6,3,1025833314848,PrimCert.small),(97,1,2,2018330157286,PrimCert.small),(367,1,2,1529453925991,PrimCert.small)]),(PrimCert.pock 1684455361 [(18371,1,2,838895364572,PrimCert.small),(91691,1,2,1554932289529,PrimCert.small)])),
  (10067,910,(PrimCert.pock 713409371 [(23633,1,2,496569537573,PrimCert.small),(30187,1,2,80365797919,PrimCert.small)]),(PrimCert.pock 119155625 [(5,4,2,29443868645,PrimCert.small),(190649,1,2,55757599193,PrimCert.small)])),
  (10091,175,(PrimCert.pock 42164533 [(2843,1,2,412806148,PrimCert.small),(14831,1,2,187523576,PrimCert.small)]),(PrimCert.pock 394799 [(103,1,2,328116387,PrimCert.small),(3833,1,2,394366053,PrimCert.small)])),
  (10139,100,PrimCert.small,PrimCert.small),
  (10271,40,(PrimCert.pock 144589 [(144589,1,2,30034649,PrimCert.small)]),(PrimCert.pock 205427 [(205427,1,2,68515816,PrimCert.small)])),
  (10301,97,(PrimCert.pock 9947 [(7,3,2,348674,PrimCert.small),(29,1,2,594689,PrimCert.small)]),(PrimCert.pock 4019 [(4019,1,2,649595,PrimCert.small)])),
  (10331,100,PrimCert.small,PrimCert.small),
  (10427,1,(PrimCert.pock 160801 [(401,2,2,16922502,PrimCert.small)]),(PrimCert.pock 21491 [(21491,1,2,16953483,PrimCert.small)])),
  (10457,58,(PrimCert.pock 35281 [(35281,1,2,44367217,PrimCert.small)]),(PrimCert.pock 31523 [(29,1,2,34505471,PrimCert.small),(1087,1,2,36504021,PrimCert.small)])),
  (10499,37,(PrimCert.pock 19549 [(113,1,2,11859672,PrimCert.small),(173,1,2,77527657,PrimCert.small)]),(PrimCert.pock 10501 [(10501,1,2,73474012,PrimCert.small)])),
  (10529,112,(PrimCert.pock 5179 [(5179,1,2,2734914,PrimCert.small)]),(PrimCert.pock 35617 [(35617,1,2,1703100,PrimCert.small)])),
  (10709,1507,(PrimCert.pock 4757917 [(349,1,2,1180686037978,PrimCert.small),(13633,1,2,961936478513,PrimCert.small)]),(PrimCert.pock 6335476 [(2,2,2,2554568458554,PrimCert.small),(7,1,2,591514266790,PrimCert.small),(226267,1,2,2607399816738,PrimCert.small)])),
  (10859,85,(PrimCert.pock 8923 [(8923,1,2,7368020,PrimCert.small)]),(PrimCert.pock 43157 [(103,1,2,9457124,PrimCert.small),(419,1,2,5132764,PrimCert.small)])),
  (10889,2020,(PrimCert.pock 68654837 [(1847,1,2,8403759143430,PrimCert.small),(37171,1,2,10559506873453,PrimCert.small)]),(PrimCert.pock 1805201633 [(23339,1,2,16246191991253,PrimCert.small),(77347,1,2,283384646470,PrimCert.small)])),
  (10937,28,(PrimCert.pock 1356361 [(859,1,2,85813326,PrimCert.small),(1579,1,2,44797309,PrimCert.small)]),(PrimCert.pock 55243 [(55243,1,2,25654407,PrimCert.small)])),
  (11057,1696,(PrimCert.pock 5355008 [(2,9,3,4105141100288,PrimCert.small),(10459,1,2,3942042052243,PrimCert.small)]),(PrimCert.pock 61864477 [(2963,1,2,3404989624678,PrimCert.small),(20879,1,2,5207360304635,PrimCert.small)])),
  (11069,70,(PrimCert.pock 38056630 [(2,1,7,19028315,PrimCert.small),(5,1,5,37424382,PrimCert.small),(3805663,1,2,33294902,(PrimCert.pock 90611 [(19,2,2,1012818,PrimCert.small),(251,1,2,736436,PrimCert.small)]))]),(PrimCert.pock 1585693 [(409,1,2,4341953,PrimCert.small),(3877,1,2,32720854,PrimCert.small)])),
  (11117,385,(PrimCert.pock 169369 [(169369,1,2,4935210925,PrimCert.small)]),(PrimCert.pock 211339 [(211339,1,2,1897185377,PrimCert.small)])),
  (11159,70,(PrimCert.pock 147275 [(5,2,2,2254738,PrimCert.small),(43,1,2,27916599,PrimCert.small),(137,1,2,34668980,PrimCert.small)]),(PrimCert.pock 10331 [(10331,1,2,32391831,PrimCert.small)])),
  (11171,511,(PrimCert.pock 892500043 [(10267,1,2,45030163375,PrimCert.small),(86929,1,2,38653023716,PrimCert.small)]),(PrimCert.pock 53672683 [(491,1,2,57875659166,PrimCert.small),(109313,1,2,38429960409,PrimCert.small)])),
  (11351,475,(PrimCert.pock 7716529 [(547,1,2,32229008334,PrimCert.small),(14107,1,2,9120689234,PrimCert.small)]),(PrimCert.pock 478264037 [(5051,1,2,43914833461,PrimCert.small),(94687,1,2,14568035243,PrimCert.small)])),
  (11489,955,(PrimCert.pock 3243860353 [(42179,1,2,444179370931,PrimCert.small),(76907,1,2,65483732616,PrimCert.small)]),(PrimCert.pock 6419723 [(127,1,2,653798470664,PrimCert.small),(50549,1,2,508683409062,PrimCert.small)])),
  (11549,70,(PrimCert.pock 12889 [(12889,1,2,16933178,PrimCert.small)]),(PrimCert.pock 1842053 [(311,1,2,39156168,PrimCert.small),(5923,1,2,13625586,PrimCert.small)])),
  (11699,715,(PrimCert.pock 1919432503 [(12539,1,2,67687962021,PrimCert.small),(153077,1,2,1038794748,PrimCert.small)]),(PrimCert.pock 16398937 [(3943,1,2,136398881807,PrimCert.small),(4159,1,2,27652563492,PrimCert.small)])),
  (11717,7,(PrimCert.pock 1944889 [(509,1,2,119975720,PrimCert.small),(3821,1,2,57678431,PrimCert.small)]),(PrimCert.pock 63737 [(63737,1,2,14127403,PrimCert.small)])),
  (11777,103,(PrimCert.pock 12871 [(61,1,2,1153773,PrimCert.small),(211,1,2,1354395,PrimCert.small)]),(PrimCert.pock 2707 [(2707,1,2,612711,PrimCert.small)])),
  (11831,85,(PrimCert.pock 75769 [(17,1,2,3609994,PrimCert.small),(4457,1,2,1925686,PrimCert.small)]),(PrimCert.pock 11443 [(11443,1,2,16074544,PrimCert.small)]))
]

def chunk3 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (11939,70,(PrimCert.pock 4954759 [(1721,1,2,43282572,PrimCert.small),(2879,1,2,15117615,PrimCert.small)]),(PrimCert.pock 12073 [(12073,1,2,42265866,PrimCert.small)])),
  (11969,100,(PrimCert.pock 17623 [(17623,1,2,742791,PrimCert.small)]),(PrimCert.pock 92311 [(92311,1,2,2711763,PrimCert.small)])),
  (12041,352,(PrimCert.pock 206627 [(206627,1,2,8811432144,PrimCert.small)]),(PrimCert.pock 225149 [(225149,1,2,3024267764,PrimCert.small)])),
  (12071,112,PrimCert.small,PrimCert.small),
  (12107,88,(PrimCert.pock 169963 [(349,1,2,2490245,PrimCert.small),(487,1,2,3768098,PrimCert.small)]),(PrimCert.pock 137941 [(137941,1,2,10181988,PrimCert.small)])),
  (12161,109,PrimCert.small,PrimCert.small),
  (12239,3580,(PrimCert.pock 55748125 [(5,4,3,100442692268332,PrimCert.small),(191,1,2,103483602690746,PrimCert.small),(467,1,2,126363968152069,PrimCert.small)]),(PrimCert.pock 21242173 [(401,1,2,59171704118825,PrimCert.small),(52973,1,2,102441337271158,PrimCert.small)])),
  (12251,3373,(PrimCert.pock 38202448 [(2,4,3,64580225979128,PrimCert.small),(23,1,2,98320625770149,PrimCert.small),(103811,1,2,473890041963,PrimCert.small)]),(PrimCert.pock 546905363 [(8779,1,2,99414019025005,PrimCert.small),(62297,1,2,39353939068023,PrimCert.small)])),
  (12377,97,(PrimCert.pock 55057 [(55057,1,2,795117,PrimCert.small)]),(PrimCert.pock 29963 [(19,2,2,980528,PrimCert.small),(83,1,2,8485749,PrimCert.small)])),
  (12539,112,PrimCert.small,PrimCert.small),
  (12611,109,(PrimCert.pock 4759 [(4759,1,2,121444,PrimCert.small)]),(PrimCert.pock 17767 [(109,1,2,136779,PrimCert.small),(163,1,2,17699,PrimCert.small)])),
  (12821,91,(PrimCert.pock 187379 [(187379,1,2,16074939,PrimCert.small)]),(PrimCert.pock 6581 [(6581,1,2,10187868,PrimCert.small)])),
  (12917,142,(PrimCert.pock 1050383 [(911,1,2,40716963,PrimCert.small),(1153,1,2,40012650,PrimCert.small)]),(PrimCert.pock 156307 [(156307,1,2,37279875,PrimCert.small)])),
  (13001,112,PrimCert.small,PrimCert.small),
  (13007,112,PrimCert.small,PrimCert.small),
  (13217,115,PrimCert.small,PrimCert.small),
  (13337,31,(PrimCert.pock 282593 [(461,1,2,114532956,PrimCert.small),(613,1,2,36469647,PrimCert.small)]),(PrimCert.pock 145043 [(145043,1,2,13037407,PrimCert.small)])),
  (13397,70,(PrimCert.pock 39367 [(39367,1,2,20707276,PrimCert.small)]),(PrimCert.pock 66851 [(66851,1,2,24032935,PrimCert.small)])),
  (13679,10,(PrimCert.pock 737557 [(29,2,2,177864782,PrimCert.small),(877,1,2,80724829,PrimCert.small)]),(PrimCert.pock 668077 [(643,1,2,175016426,PrimCert.small),(1039,1,2,27925078,PrimCert.small)])),
  (13691,1519,(PrimCert.pock 8787037 [(7,1,2,292673111567,PrimCert.small),(983,1,2,2709809448681,PrimCert.small),(1277,1,2,1333965806537,PrimCert.small)]),(PrimCert.pock 2837060 [(2,2,2,2630461035210,PrimCert.small),(5,1,2,1891274813744,PrimCert.small),(141853,1,2,1757302559630,PrimCert.small)])),
  (13709,892,(PrimCert.pock 203546479 [(5237,1,2,10707308397,PrimCert.small),(38867,1,2,502595439732,PrimCert.small)]),(PrimCert.pock 611453622918 [(2,1,3,305726811459,PrimCert.small),(3,1,3,301416668645,PrimCert.small),(41,1,2,154373344822,PrimCert.small),(71,1,2,744717176,PrimCert.small),(35008223,1,2,335680238973,(PrimCert.pock 921269 [(757,1,2,29643218,PrimCert.small),(1217,1,2,31194340,PrimCert.small)]))])),
  (13721,115,PrimCert.small,PrimCert.small),
  (13757,103,(PrimCert.pock 133919 [(133919,1,2,2456449,PrimCert.small)]),(PrimCert.pock 137639 [(137639,1,2,8949834,PrimCert.small)])),
  (13829,385,(PrimCert.pock 45155713 [(457,1,2,6201136553,PrimCert.small),(98809,1,2,1594810348,PrimCert.small)]),(PrimCert.pock 485467 [(83,1,2,2205017024,PrimCert.small),(5849,1,2,6680541076,PrimCert.small)])),
  (13877,145,(PrimCert.pock 8273 [(8273,1,2,38339893,PrimCert.small)]),(PrimCert.pock 48661 [(48661,1,2,44583749,PrimCert.small)])),
  (13901,100,(PrimCert.pock 4909 [(4909,1,2,4785283,PrimCert.small)]),(PrimCert.pock 40259 [(127,1,2,12142375,PrimCert.small),(317,1,2,14407015,PrimCert.small)])),
  (13931,58,(PrimCert.pock 106751 [(106751,1,2,87843386,PrimCert.small)]),(PrimCert.pock 9305129 [(1231,1,2,49513727,PrimCert.small),(7559,1,2,25766161,PrimCert.small)])),
  (13997,202,(PrimCert.pock 89269 [(89269,1,2,83382674,PrimCert.small)]),(PrimCert.pock 106367 [(106367,1,2,313335140,PrimCert.small)])),
  (14009,25,(PrimCert.pock 407117 [(443,1,2,137085741,PrimCert.small),(919,1,2,115563287,PrimCert.small)]),(PrimCert.pock 585397 [(107,1,5,115622335,PrimCert.small),(5471,1,2,133328908,PrimCert.small)])),
  (14081,736,(PrimCert.pock 6769883 [(263,1,2,14714090889,PrimCert.small),(25741,1,2,124328753771,PrimCert.small)]),(PrimCert.pock 278377588962 [(2,1,2,139188794481,PrimCert.small),(3,2,2,3509423327,PrimCert.small),(11,1,2,209001618962,PrimCert.small),(1405947419,1,2,120415660936,(PrimCert.pock 7898581 [(1609,1,2,381804128,PrimCert.small),(4909,1,2,270677491,PrimCert.small)]))])),
  (14249,310,(PrimCert.pock 113341 [(113341,1,2,6524006041,PrimCert.small)]),(PrimCert.pock 6699586512 [(2,4,5,3349793256,PrimCert.small),(3,1,2,5196347587,PrimCert.small),(139574719,1,2,4338674633,(PrimCert.pock 112379 [(109,1,2,62435462,PrimCert.small),(1031,1,2,65815041,PrimCert.small)]))])),
  (14321,154,(PrimCert.pock 44089 [(44089,1,2,6345649,PrimCert.small)]),(PrimCert.pock 63961 [(167,1,2,1621520,PrimCert.small),(383,1,2,88100695,PrimCert.small)])),
  (14387,133,(PrimCert.pock 8681 [(8681,1,2,10242298,PrimCert.small)]),(PrimCert.pock 14087 [(14087,1,2,2268201,PrimCert.small)])),
  (14447,175,(PrimCert.pock 19867 [(19867,1,2,44359699,PrimCert.small)]),(PrimCert.pock 4362131 [(1087,1,2,129524318,PrimCert.small),(4013,1,2,210962716,PrimCert.small)])),
  (14549,2035,(PrimCert.pock 233953219 [(2473,1,2,14054929702717,PrimCert.small),(94603,1,2,3545126898240,PrimCert.small)]),(PrimCert.pock 57317389 [(3373,1,2,4766009842686,PrimCert.small),(16993,1,2,14205463970560,PrimCert.small)])),
  (14561,49,(PrimCert.pock 30703 [(30703,1,2,19306033,PrimCert.small)]),(PrimCert.pock 14713 [(14713,1,2,63605508,PrimCert.small)])),
  (14591,2785,(PrimCert.pock 11027285 [(5,1,2,42472046715576,PrimCert.small),(1381,1,2,27502329635123,PrimCert.small),(1597,1,2,58468236513365,PrimCert.small)]),(PrimCert.pock 26366777 [(293,1,2,3521352161276,PrimCert.small),(89989,1,2,28469482863640,PrimCert.small)])),
  (14627,247,(PrimCert.pock 61483 [(61483,1,2,515756849,PrimCert.small)]),(PrimCert.pock 101687 [(61,1,2,1341512510,PrimCert.small),(1667,1,2,1661049216,PrimCert.small)])),
  (14867,121,PrimCert.small,PrimCert.small),
  (15137,163,(PrimCert.pock 76249 [(76249,1,2,102657472,PrimCert.small)]),(PrimCert.pock 16087 [(16087,1,2,37468557,PrimCert.small)])),
  (15269,100,(PrimCert.pock 126193 [(53,1,2,473819,PrimCert.small),(2381,1,2,23713131,PrimCert.small)]),(PrimCert.pock 16949 [(17,1,2,22673645,PrimCert.small),(997,1,2,22698112,PrimCert.small)])),
  (15287,76,(PrimCert.pock 22614799 [(4423,1,2,83735117,PrimCert.small),(5113,1,2,18976335,PrimCert.small)]),(PrimCert.pock 5025511 [(1283,1,2,68997993,PrimCert.small),(3917,1,2,34281063,PrimCert.small)])),
  (15329,67,(PrimCert.pock 2554471 [(17,2,2,5197654,PrimCert.small),(8839,1,2,103073011,PrimCert.small)]),(PrimCert.pock 1398877 [(457,1,2,58942538,PrimCert.small),(3061,1,2,69972912,PrimCert.small)])),
  (15359,835,(PrimCert.pock 464941242790 [(2,1,7,232470621395,PrimCert.small),(5,1,3,356460565146,PrimCert.small),(17,1,2,433114890317,PrimCert.small),(2734948487,1,2,382123283391,(PrimCert.pock 147151 [(147151,1,2,1170878787,PrimCert.small)]))]),(PrimCert.pock 1112904 [(2,3,5,232470621396,PrimCert.small),(3,2,2,111904802508,PrimCert.small),(13,1,2,271075741218,PrimCert.small),(29,1,2,459339705150,PrimCert.small),(41,1,2,337864707672,PrimCert.small)])),
  (15581,103,(PrimCert.pock 148921 [(148921,1,2,15658888,PrimCert.small)]),(PrimCert.pock 33227 [(149,1,2,14349635,PrimCert.small),(223,1,2,2125083,PrimCert.small)])),
  (15641,241,(PrimCert.pock 22514423 [(4493,1,2,321101908,PrimCert.small),(5011,1,2,159813686,PrimCert.small)]),(PrimCert.pock 75787 [(75787,1,2,330922311,PrimCert.small)])),
  (15647,733,(PrimCert.pock 9729347 [(173,1,2,259571652470,PrimCert.small),(56239,1,2,26768862541,PrimCert.small)]),(PrimCert.pock 96288173 [(421,1,2,24593311015,PrimCert.small),(228713,1,2,63792665810,PrimCert.small)])),
  (15731,133,(PrimCert.pock 2293 [(2293,1,2,3222781,PrimCert.small)]),(PrimCert.pock 4597 [(4597,1,2,1364615,PrimCert.small)])),
  (15737,100,(PrimCert.pock 139463 [(89,1,2,2935685,PrimCert.small),(1567,1,2,20285099,PrimCert.small)]),(PrimCert.pock 9377 [(9377,1,2,9733567,PrimCert.small)])),
  (15887,112,(PrimCert.pock 139697 [(139697,1,2,8714977,PrimCert.small)]),(PrimCert.pock 7541 [(7541,1,2,7937671,PrimCert.small)]))
]

def chunk4 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (15971,22,(PrimCert.pock 2180429 [(431,1,2,168975823,PrimCert.small),(5059,1,2,145012298,PrimCert.small)]),(PrimCert.pock 256247 [(151,1,2,62767659,PrimCert.small),(1697,1,2,4337087,PrimCert.small)])),
  (16061,154,(PrimCert.pock 9479 [(9479,1,2,50919473,PrimCert.small)]),(PrimCert.pock 108517 [(108517,1,2,30381652,PrimCert.small)])),
  (16067,430,(PrimCert.pock 619664833 [(5779,1,2,23090728042,PrimCert.small),(107227,1,2,7756708410,PrimCert.small)]),(PrimCert.pock 118769093 [(2243,1,2,20925118793,PrimCert.small),(52951,1,2,603386683,PrimCert.small)])),
  (16139,127,PrimCert.small,PrimCert.small),
  (16187,115,(PrimCert.pock 141509 [(141509,1,2,49038,PrimCert.small)]),(PrimCert.pock 24371 [(24371,1,2,6159414,PrimCert.small)])),
  (16229,787,(PrimCert.pock 363777860386 [(2,1,2,181888930193,PrimCert.small),(82349,1,2,75033662740,PrimCert.small),(2208757,1,2,115182513116,(PrimCert.pock 16733 [(29,1,2,964951,PrimCert.small),(577,1,2,564554,PrimCert.small)]))]),(PrimCert.pock 363777860388 [(2,2,2,181888930194,PrimCert.small),(3,1,2,108469626772,PrimCert.small),(30841,1,2,149201783140,PrimCert.small),(982939,1,2,356620080931,(PrimCert.pock 14893 [(53,1,2,680338,PrimCert.small),(281,1,2,180843,PrimCert.small)]))])),
  (16361,166,(PrimCert.pock 14389 [(14389,1,2,28864589,PrimCert.small)]),(PrimCert.pock 59341 [(59341,1,2,15239022,PrimCert.small)])),
  (16451,127,PrimCert.small,PrimCert.small),
  (16631,100,(PrimCert.pock 43970260 [(2,2,2,21985130,PrimCert.small),(5,1,2,33736715,PrimCert.small),(2198513,1,2,8977259,(PrimCert.pock 137407 [(313,1,2,1175171,PrimCert.small),(439,1,2,872277,PrimCert.small)]))]),(PrimCert.pock 61583 [(61583,1,2,34509335,PrimCert.small)])),
  (16649,370,(PrimCert.pock 39081901 [(853,1,2,4334796000,PrimCert.small),(45817,1,2,7179803079,PrimCert.small)]),(PrimCert.pock 1531163 [(829,1,2,8164107988,PrimCert.small),(1847,1,2,6983420818,PrimCert.small)])),
  (16691,136,(PrimCert.pock 40727 [(139,1,2,1899486,PrimCert.small),(293,1,2,1852445,PrimCert.small)]),(PrimCert.pock 5839 [(5839,1,2,2219177,PrimCert.small)])),
  (16829,1330,(PrimCert.pock 894971659 [(677,1,2,2235750306009,PrimCert.small),(929,1,2,2305117271076,PrimCert.small),(1423,1,2,339646323607,PrimCert.small)]),(PrimCert.pock 3732844 [(2,2,2,1534876395186,PrimCert.small),(389,1,2,864018970854,PrimCert.small),(2399,1,2,2681453053411,PrimCert.small)])),
  (16901,91,(PrimCert.pock 24851 [(24851,1,2,45706009,PrimCert.small)]),(PrimCert.pock 27767 [(27767,1,2,57392398,PrimCert.small)])),
  (16979,205,(PrimCert.pock 51929 [(51929,1,2,485246765,PrimCert.small)]),(PrimCert.pock 1515223 [(1181,1,2,75814190,PrimCert.small),(1283,1,2,447896316,PrimCert.small)])),
  (17027,97,(PrimCert.pock 23981 [(23981,1,2,17222166,PrimCert.small)]),(PrimCert.pock 568961 [(137,1,2,30772638,PrimCert.small),(4153,1,2,5314061,PrimCert.small)])),
  (17189,2857,(PrimCert.pock 11898139 [(11,1,2,52251585545218,PrimCert.small),(269,1,2,54544140780166,PrimCert.small),(4021,1,2,56750984362907,PrimCert.small)]),(PrimCert.pock 32792143 [(211,1,2,54892093553198,PrimCert.small),(155413,1,2,47202471361278,PrimCert.small)])),
  (17207,133,PrimCert.small,PrimCert.small),
  (17291,253,(PrimCert.pock 110723 [(263,1,2,2074672107,PrimCert.small),(421,1,2,937823285,PrimCert.small)]),(PrimCert.pock 150377 [(150377,1,2,1175398279,PrimCert.small)])),
  (17387,97,(PrimCert.pock 102659 [(251,1,2,16561573,PrimCert.small),(409,1,2,41632808,PrimCert.small)]),(PrimCert.pock 44017 [(44017,1,2,4903942,PrimCert.small)])),
  (17417,115,(PrimCert.pock 38707 [(38707,1,2,16175063,PrimCert.small)]),(PrimCert.pock 292883 [(109,1,2,17517357,PrimCert.small),(2687,1,2,1501555,PrimCert.small)])),
  (17489,1960,(PrimCert.pock 130430119 [(7069,1,2,105329255642,PrimCert.small),(18451,1,2,765817589485,PrimCert.small)]),(PrimCert.pock 1319601601 [(22303,1,2,11032589877545,PrimCert.small),(59167,1,2,5107647722362,PrimCert.small)])),
  (17579,10,(PrimCert.pock 100169 [(100169,1,2,173930800,PrimCert.small)]),(PrimCert.pock 39229 [(39229,1,2,238602163,PrimCert.small)])),
  (17597,133,PrimCert.small,PrimCert.small),
  (17657,217,(PrimCert.pock 21656071 [(1061,1,2,851083568,PrimCert.small),(20411,1,2,724334916,PrimCert.small)]),(PrimCert.pock 46829 [(46829,1,2,597716336,PrimCert.small)])),
  (17681,133,PrimCert.small,PrimCert.small),
  (17747,583,(PrimCert.pock 4280813 [(1279,1,2,80170275541,PrimCert.small),(3347,1,2,90100441912,PrimCert.small)]),(PrimCert.pock 1235422247 [(7717,1,2,16694095227,PrimCert.small),(160091,1,2,2816562950,PrimCert.small)])),
  (17789,1090,(PrimCert.pock 2023930 [(2,1,2,684813918905,PrimCert.small),(5,1,2,182876119019,PrimCert.small),(202393,1,2,38262515378,PrimCert.small)]),(PrimCert.pock 325172801 [(3049,1,2,1285247734035,PrimCert.small),(106649,1,2,360017039329,PrimCert.small)])),
  (17837,133,PrimCert.small,PrimCert.small),
  (17909,2977,(PrimCert.pock 9119459 [(83,1,2,42182189454536,PrimCert.small),(109873,1,2,64222130027234,PrimCert.small)]),(PrimCert.pock 78227302947378 [(2,1,2,39113651473689,PrimCert.small),(3,1,2,52452932838983,PrimCert.small),(13,1,2,57965545645661,PrimCert.small),(29,1,2,49218211474372,PrimCert.small),(34583246219,1,2,68277180953497,(PrimCert.pock 34583246218 [(2,1,2,17291623109,PrimCert.small),(67,1,2,29260042671,PrimCert.small),(258083927,1,2,29594305774,(PrimCert.pock 174617 [(174617,1,2,66494667,PrimCert.small)]))]))])),
  (17921,556,(PrimCert.pock 6939949 [(739,1,2,70803798735,PrimCert.small),(9391,1,2,40807366193,PrimCert.small)]),(PrimCert.pock 455947187 [(3457,1,2,73821776302,PrimCert.small),(131891,1,2,15898308324,PrimCert.small)])),
  (17957,136,(PrimCert.pock 9376 [(2,5,3,145328,PrimCert.small),(293,1,3,1593,PrimCert.small)]),(PrimCert.pock 48443 [(193,1,2,68933,PrimCert.small),(251,1,2,266720,PrimCert.small)])),
  (17987,130,(PrimCert.pock 84407 [(84407,1,2,1030299,PrimCert.small)]),(PrimCert.pock 2525 [(5,2,2,1149696,PrimCert.small),(101,1,2,1078149,PrimCert.small)])),
  (18041,184,(PrimCert.pock 22189 [(22189,1,2,29574014,PrimCert.small)]),(PrimCert.pock 30539 [(30539,1,2,7682206,PrimCert.small)])),
  (18047,91,(PrimCert.pock 25903 [(25903,1,2,89828375,PrimCert.small)]),(PrimCert.pock 1025536 [(2,9,7,47687424,PrimCert.small),(2003,1,2,15834689,PrimCert.small)])),
  (18059,1027,(PrimCert.pock 2127743 [(859,1,2,598353055041,PrimCert.small),(2477,1,2,410110494858,PrimCert.small)]),(PrimCert.pock 6436471 [(2417,1,2,41517545839,PrimCert.small),(2663,1,2,408018994826,PrimCert.small)])),
  (18119,145,(PrimCert.pock 8444980 [(2,2,2,4222490,PrimCert.small),(5,1,2,7074462,PrimCert.small),(422249,1,2,1104808,(PrimCert.pock 1123 [(1123,1,2,76810,PrimCert.small)]))]),(PrimCert.pock 15467 [(15467,1,2,5250117,PrimCert.small)])),
  (18131,127,(PrimCert.pock 57259 [(57259,1,2,1793558,PrimCert.small)]),(PrimCert.pock 111337 [(111337,1,2,401693,PrimCert.small)])),
  (18251,130,(PrimCert.pock 14041 [(19,1,2,31773,PrimCert.small),(739,1,2,406206,PrimCert.small)]),(PrimCert.pock 152111 [(152111,1,2,1033241,PrimCert.small)])),
  (18287,133,(PrimCert.pock 44717 [(97,1,2,29559,PrimCert.small),(461,1,2,260512,PrimCert.small)]),(PrimCert.pock 59623 [(109,1,2,18469,PrimCert.small),(547,1,2,148966,PrimCert.small)])),
  (18311,151,(PrimCert.pock 7331 [(7331,1,2,9467894,PrimCert.small)]),(PrimCert.pock 720009 [(3,5,2,5004881,PrimCert.small),(2963,1,2,1038154,PrimCert.small)])),
  (18521,175,(PrimCert.pock 44531 [(44531,1,2,97553153,PrimCert.small)]),(PrimCert.pock 98459 [(98459,1,2,54589571,PrimCert.small)])),
  (18539,322,(PrimCert.pock 5083921 [(1187,1,2,6812473240,PrimCert.small),(4283,1,2,6839874706,PrimCert.small)]),(PrimCert.pock 604139279 [(13681,1,2,6123460217,PrimCert.small),(44159,1,2,3995389262,PrimCert.small)])),
  (18911,112,(PrimCert.pock 101347 [(101347,1,2,38829854,PrimCert.small)]),(PrimCert.pock 8053 [(8053,1,2,32280533,PrimCert.small)])),
  (18917,91,(PrimCert.pock 70969 [(70969,1,2,52925747,PrimCert.small)]),(PrimCert.pock 30707 [(30707,1,2,4688529,PrimCert.small)])),
  (19079,175,(PrimCert.pock 58727 [(58727,1,2,122158823,PrimCert.small)]),(PrimCert.pock 358361 [(223,1,2,22852660,PrimCert.small),(1607,1,2,109787259,PrimCert.small)])),
  (19139,1177,(PrimCert.pock 865712021 [(26459,1,2,21040629216,PrimCert.small),(32719,1,2,676153388790,PrimCert.small)]),(PrimCert.pock 2663946 [(2,1,3,933237558639,PrimCert.small),(3,2,2,857130615389,PrimCert.small),(147997,1,2,1392715583463,PrimCert.small)])),
  (19181,133,(PrimCert.pock 79507 [(43,3,2,508260,PrimCert.small)]),(PrimCert.pock 28541 [(28541,1,2,463072,PrimCert.small)])),
  (19211,139,PrimCert.small,PrimCert.small),
  (19379,460,(PrimCert.pock 28422241 [(1493,1,2,32225496455,PrimCert.small),(19037,1,2,31140392733,PrimCert.small)]),(PrimCert.pock 197383 [(197383,1,2,8970953459,PrimCert.small)])),
  (19421,139,PrimCert.small,PrimCert.small),
  (19427,142,(PrimCert.pock 54331 [(54331,1,2,316002,PrimCert.small)]),(PrimCert.pock 5488 [(2,4,5,271656,PrimCert.small),(7,3,2,105888,PrimCert.small)])),
  (19469,2287,(PrimCert.pock 11392453 [(73,1,2,2931221065019,PrimCert.small),(156061,1,2,22326128254539,PrimCert.small)]),(PrimCert.pock 11442048 [(2,7,13,13576739406144,PrimCert.small),(3,1,2,26196032094583,PrimCert.small),(83,1,2,23396515039509,PrimCert.small),(359,1,2,2425704664702,PrimCert.small)])),
  (19541,139,PrimCert.small,PrimCert.small),
  (19697,1705,(PrimCert.pock 564202963 [(2389,1,2,8321648975675,PrimCert.small),(236167,1,2,3549602105232,PrimCert.small)]),(PrimCert.pock 23929111 [(617,1,2,7770820922993,PrimCert.small),(38783,1,2,3940521373516,PrimCert.small)])),
  (19751,181,(PrimCert.pock 604501 [(227,1,2,149643017,PrimCert.small),(2663,1,2,12558017,PrimCert.small)]),(PrimCert.pock 128813 [(128813,1,2,124307508,PrimCert.small)])),
  (19841,142,PrimCert.small,PrimCert.small),
  (19889,340,(PrimCert.pock 2072533 [(113,1,2,5969312117,PrimCert.small),(18341,1,2,310336708,PrimCert.small)]),(PrimCert.pock 138796907 [(1499,1,2,7461618347,PrimCert.small),(92593,1,2,2799130073,PrimCert.small)]))
]

def chunk5 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (19961,3256,(PrimCert.pock 18283399 [(577,1,2,8567154985805,PrimCert.small),(31687,1,2,42927202719828,PrimCert.small)]),(PrimCert.pock 118315961 [(5351,1,2,95550051906501,PrimCert.small),(22111,1,2,27918319181864,PrimCert.small)])),
  (19991,133,(PrimCert.pock 94631 [(173,1,2,1457351,PrimCert.small),(547,1,2,5240658,PrimCert.small)]),(PrimCert.pock 3491 [(3491,1,2,4094883,PrimCert.small)])),
  (20021,85,(PrimCert.pock 233911 [(233911,1,2,53342354,PrimCert.small)]),(PrimCert.pock 17393 [(17393,1,2,23314278,PrimCert.small)])),
  (20147,142,PrimCert.small,PrimCert.small),
  (20231,169,(PrimCert.pock 107747 [(107747,1,2,25122626,PrimCert.small)]),(PrimCert.pock 136057 [(136057,1,2,61882234,PrimCert.small)])),
  (20357,220,(PrimCert.pock 152287 [(152287,1,2,646836541,PrimCert.small)]),(PrimCert.pock 68443 [(68443,1,2,322169319,PrimCert.small)])),
  (20441,142,PrimCert.small,PrimCert.small),
  (20477,136,(PrimCert.pock 4021 [(4021,1,2,3437170,PrimCert.small)]),(PrimCert.pock 4993 [(4993,1,2,1695452,PrimCert.small)])),
  (20507,202,(PrimCert.pock 255881 [(41,1,2,124928597,PrimCert.small),(79,2,2,290196317,PrimCert.small)]),(PrimCert.pock 35429 [(71,1,2,140665011,PrimCert.small),(499,1,2,237237334,PrimCert.small)])),
  (20549,2860,(PrimCert.pock 13249313 [(7,1,2,23664263195523,PrimCert.small),(11,1,2,8110346886041,PrimCert.small),(172069,1,2,29582519139696,PrimCert.small)]),(PrimCert.pock 8522517 [(3,1,3,49063629496697,PrimCert.small),(97,1,2,40102878081329,PrimCert.small),(29287,1,2,6505702271329,PrimCert.small)])),
  (20639,142,PrimCert.small,PrimCert.small),
  (20717,247,(PrimCert.pock 78163 [(78163,1,2,112140061,PrimCert.small)]),(PrimCert.pock 126911 [(179,1,2,1362868229,PrimCert.small),(709,1,2,955821896,PrimCert.small)])),
  (20747,760,(PrimCert.pock 4031689 [(241,1,2,45477284418,PrimCert.small),(16729,1,2,185338563124,PrimCert.small)]),(PrimCert.pock 1476596497 [(7393,1,2,270839998506,PrimCert.small),(199729,1,2,297045990105,PrimCert.small)])),
  (20771,145,PrimCert.small,PrimCert.small),
  (20807,115,(PrimCert.pock 17099 [(17099,1,2,44561703,PrimCert.small)]),(PrimCert.pock 479057 [(163,1,2,46107369,PrimCert.small),(2939,1,2,53844002,PrimCert.small)])),
  (20897,148,(PrimCert.pock 8179 [(8179,1,2,670067,PrimCert.small)]),(PrimCert.pock 3931 [(3931,1,2,418359,PrimCert.small)])),
  (20981,145,PrimCert.small,PrimCert.small),
  (21011,88,(PrimCert.pock 23111 [(11,2,2,63969161,PrimCert.small),(191,1,2,90322153,PrimCert.small)]),(PrimCert.pock 171553 [(171553,1,2,161656655,PrimCert.small)])),
  (21017,691,(PrimCert.pock 647791 [(557,1,2,168232913447,PrimCert.small),(1163,1,2,97439781761,PrimCert.small)]),(PrimCert.pock 2480468857 [(24611,1,2,137030706488,PrimCert.small),(100787,1,2,186338587040,PrimCert.small)])),
  (21059,145,PrimCert.small,PrimCert.small),
  (21191,103,(PrimCert.pock 206603 [(206603,1,2,1150348,PrimCert.small)]),(PrimCert.pock 79757 [(79757,1,2,73483685,PrimCert.small)])),
  (21317,73,(PrimCert.pock 25747 [(25747,1,2,238734726,PrimCert.small)]),(PrimCert.pock 1290991 [(13,2,2,129454690,PrimCert.small),(7639,1,2,214707489,PrimCert.small)])),
  (21377,142,(PrimCert.pock 147151 [(147151,1,2,148158,PrimCert.small)]),(PrimCert.pock 8759 [(19,1,2,983815,PrimCert.small),(461,1,2,1268282,PrimCert.small)])),
  (21491,157,(PrimCert.pock 15583 [(15583,1,2,4100120,PrimCert.small)]),(PrimCert.pock 72269 [(72269,1,2,8866608,PrimCert.small)])),
  (21521,952,(PrimCert.pock 1151236703 [(8171,1,2,371534160648,PrimCert.small),(140893,1,2,247700893016,PrimCert.small)]),(PrimCert.pock 2053181 [(13,2,2,560396177537,PrimCert.small),(12149,1,2,614609301810,PrimCert.small)])),
  (21557,58,(PrimCert.pock 233417 [(233417,1,2,259585107,PrimCert.small)]),(PrimCert.pock 1622477 [(271,1,2,256698058,PrimCert.small),(5987,1,2,248953959,PrimCert.small)])),
  (21587,160,(PrimCert.pock 20753 [(20753,1,2,8770215,PrimCert.small)]),(PrimCert.pock 16267 [(16267,1,2,5701322,PrimCert.small)])),
  (21599,760,(PrimCert.pock 38071073 [(3257,1,2,306096410847,PrimCert.small),(11689,1,2,99951394686,PrimCert.small)]),(PrimCert.pock 583446 [(2,1,2,154568556381,PrimCert.small),(3,1,2,110645759144,PrimCert.small),(97241,1,2,117808382949,PrimCert.small)])),
  (21611,109,(PrimCert.pock 190873 [(163,1,2,916312,PrimCert.small),(1171,1,2,15346583,PrimCert.small)]),(PrimCert.pock 166093 [(37,1,2,44103386,PrimCert.small),(67,2,2,19328133,PrimCert.small)])),
  (21647,100,(PrimCert.pock 21587 [(21587,1,2,37683794,PrimCert.small)]),(PrimCert.pock 54479 [(157,1,2,42746563,PrimCert.small),(347,1,2,71206932,PrimCert.small)])),
  (21737,2098,(PrimCert.pock 6215998 [(2,1,2,9591617469893,PrimCert.small),(619,1,2,7379295019609,PrimCert.small),(5021,1,2,15061367498887,PrimCert.small)]),(PrimCert.pock 9182452 [(2,2,2,9591617469894,PrimCert.small),(61,1,2,8101601873222,PrimCert.small),(37633,1,2,12397414404191,PrimCert.small)])),
  (21839,2785,(PrimCert.pock 103556983 [(4967,1,2,47566981168845,PrimCert.small),(20849,1,2,23318959037648,PrimCert.small)]),(PrimCert.pock 571910809 [(14957,1,2,37204264542008,PrimCert.small),(38237,1,2,6869066697542,PrimCert.small)])),
  (22037,148,PrimCert.small,PrimCert.small),
  (22091,1465,(PrimCert.pock 1623001889 [(12329,1,2,1546346550854,PrimCert.small),(131641,1,2,1020080097116,PrimCert.small)]),(PrimCert.pock 11936363099 [(87643,1,2,752488438040,PrimCert.small),(136193,1,2,3627313861735,PrimCert.small)])),
  (22109,3232,(PrimCert.pock 16913735119 [(108379,1,2,32678504013312,PrimCert.small),(156061,1,2,41372325574015,PrimCert.small)]),(PrimCert.pock 316220029 [(3181,1,2,75496930670320,PrimCert.small),(99409,1,2,78810268378782,PrimCert.small)])),
  (22157,1150,(PrimCert.pock 1872554 [(2,1,13,845445959399,PrimCert.small),(71,1,2,874187291309,PrimCert.small),(13187,1,2,275637894349,PrimCert.small)]),(PrimCert.pock 2780400 [(2,4,11,845445959400,PrimCert.small),(3,1,3,357223685914,PrimCert.small),(5,2,2,1004936537526,PrimCert.small),(7,1,3,607080420950,PrimCert.small),(331,1,2,898107973606,PrimCert.small)])),
  (22271,148,PrimCert.small,PrimCert.small),
  (22277,1777,(PrimCert.pock 51866624 [(2,10,3,4915529623040,PrimCert.small),(50651,1,2,1085750001746,PrimCert.small)]),(PrimCert.pock 3646158 [(2,1,2,4915529623041,PrimCert.small),(3,1,2,3160587093304,PrimCert.small),(31,1,2,3095756949494,PrimCert.small),(19603,1,2,6629680754615,PrimCert.small)])),
  (22367,148,PrimCert.small,PrimCert.small),
  (22481,67,(PrimCert.pock 38861 [(38861,1,2,166231887,PrimCert.small)]),(PrimCert.pock 165497 [(167,1,2,71560926,PrimCert.small),(991,1,2,310523489,PrimCert.small)])),
  (22541,154,(PrimCert.pock 98627 [(98627,1,2,120185,PrimCert.small)]),(PrimCert.pock 2557 [(2557,1,2,281245,PrimCert.small)])),
  (22571,7,(PrimCert.pock 25999 [(25999,1,2,154273084,PrimCert.small)]),(PrimCert.pock 226043 [(19,1,2,65002407,PrimCert.small),(11897,1,2,302338685,PrimCert.small)])),
  (22619,175,(PrimCert.pock 173233 [(107,1,2,36899786,PrimCert.small),(1619,1,2,6770965,PrimCert.small)]),(PrimCert.pock 8629 [(8629,1,2,28190355,PrimCert.small)])),
  (22637,1600,(PrimCert.pock 15174904 [(2,3,3,3219105497684,PrimCert.small),(179,1,2,1025627151687,PrimCert.small),(10597,1,2,5599842743926,PrimCert.small)]),(PrimCert.pock 17311207 [(3331,1,2,4464703054622,PrimCert.small),(5197,1,2,2072201491257,PrimCert.small)])),
  (22697,157,(PrimCert.pock 190523 [(190523,1,2,2067655,PrimCert.small)]),(PrimCert.pock 2029 [(2029,1,2,1556672,PrimCert.small)])),
  (22739,3505,(PrimCert.pock 2510244707 [(26459,1,2,32836328495389,PrimCert.small),(94873,1,2,143359758550888,PrimCert.small)]),(PrimCert.pock 13432909 [(7,3,2,45698134676840,PrimCert.small),(39163,1,2,41599001257407,PrimCert.small)])),
  (22859,307,(PrimCert.pock 1295509 [(587,1,2,1329584730,PrimCert.small),(2207,1,2,3682075428,PrimCert.small)]),(PrimCert.pock 1135591 [(107,1,2,319458272,PrimCert.small),(10613,1,2,3520919619,PrimCert.small)])),
  (22961,202,(PrimCert.pock 107923 [(107923,1,2,252066766,PrimCert.small)]),(PrimCert.pock 122263 [(122263,1,2,252149087,PrimCert.small)])),
  (23027,133,(PrimCert.pock 187463 [(187463,1,2,26018057,PrimCert.small)]),(PrimCert.pock 6257 [(6257,1,2,17464554,PrimCert.small)])),
  (23039,217,(PrimCert.pock 578402716 [(2,2,2,289201358,PrimCert.small),(313,1,2,45564796,PrimCert.small),(461983,1,2,441830694,(PrimCert.pock 2081 [(2081,1,2,258010,PrimCert.small)]))]),(PrimCert.pock 2241871 [(503,1,2,203729659,PrimCert.small),(4457,1,2,531122599,PrimCert.small)])),
  (23057,100,(PrimCert.pock 21407 [(21407,1,2,26774686,PrimCert.small)]),(PrimCert.pock 238775 [(5,2,2,143505553,PrimCert.small),(9551,1,2,138327318,PrimCert.small)])),
  (23201,61,(PrimCert.pock 357991 [(271,1,2,146676078,PrimCert.small),(1321,1,2,39095683,PrimCert.small)]),(PrimCert.pock 45863 [(45863,1,2,213912274,PrimCert.small)])),
  (23291,1465,(PrimCert.pock 3280619 [(907,1,2,2341520168511,PrimCert.small),(3617,1,2,1314984093586,PrimCert.small)]),(PrimCert.pock 274439701 [(1289,1,2,3061043785941,PrimCert.small),(212909,1,2,201634409234,PrimCert.small)])),
  (23369,145,(PrimCert.pock 68681 [(173,1,2,2546475,PrimCert.small),(397,1,2,3752346,PrimCert.small)]),(PrimCert.pock 43607 [(43607,1,2,2573577,PrimCert.small)])),
  (23537,247,(PrimCert.pock 2379917 [(167,1,2,1189794731,PrimCert.small),(14251,1,2,24701272,PrimCert.small)]),(PrimCert.pock 58506293 [(4967,1,2,730247732,PrimCert.small),(11779,1,2,85749856,PrimCert.small)])),
  (23561,154,PrimCert.small,PrimCert.small),
  (23627,22,(PrimCert.pock 211699 [(31,1,2,99792823,PrimCert.small),(6829,1,2,258384728,PrimCert.small)]),(PrimCert.pock 22316603 [(1973,1,2,142665722,PrimCert.small),(11311,1,2,382625204,PrimCert.small)])),
  (23669,427,(PrimCert.pock 25172996026 [(2,1,2,12586498013,PrimCert.small),(61,1,2,23633755453,PrimCert.small),(73,1,2,19191494231,PrimCert.small),(2826521,1,2,218645697,(PrimCert.pock 70663 [(70663,1,2,1359067,PrimCert.small)]))]),(PrimCert.pock 637033 [(283,1,2,9636414664,PrimCert.small),(2251,1,2,16377826747,PrimCert.small)])),
  (23687,952,(PrimCert.pock 39185753 [(1973,1,2,365173244172,PrimCert.small),(19861,1,2,290208877399,PrimCert.small)]),(PrimCert.pock 1041042 [(2,1,2,389506384821,PrimCert.small),(3,1,3,30243620461,PrimCert.small),(29,1,2,272525492447,PrimCert.small),(31,1,2,128435234838,PrimCert.small),(193,1,2,467770409718,PrimCert.small)])),
  (23741,175,(PrimCert.pock 100829 [(100829,1,2,29499712,PrimCert.small)]),(PrimCert.pock 298048 [(2,6,5,23694816,PrimCert.small),(4657,1,2,5789697,PrimCert.small)])),
  (23831,160,(PrimCert.pock 39119 [(39119,1,2,801940,PrimCert.small)]),(PrimCert.pock 47417 [(47417,1,2,1974767,PrimCert.small)]))
]

def chunk6 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (23909,3415,(PrimCert.pock 38083745 [(5,1,2,105696876808672,PrimCert.small),(7,1,2,83002086299824,PrimCert.small),(23,1,2,57941145106927,PrimCert.small),(47309,1,2,105074491050583,PrimCert.small)]),(PrimCert.pock 16222104 [(2,3,5,67725199659636,PrimCert.small),(3,2,7,17669333111334,PrimCert.small),(225307,1,2,89158612061176,PrimCert.small)])),
  (24107,208,(PrimCert.pock 777523 [(73,1,2,206940704,PrimCert.small),(10651,1,2,264264086,PrimCert.small)]),(PrimCert.pock 522779 [(139,1,2,294671847,PrimCert.small),(3761,1,2,9710772,PrimCert.small)])),
  (24179,160,(PrimCert.pock 10975 [(5,2,2,1844805,PrimCert.small),(439,1,2,292445,PrimCert.small)]),(PrimCert.pock 1457 [(31,1,2,1624489,PrimCert.small),(47,1,2,2018405,PrimCert.small)])),
  (24371,1021,(PrimCert.pock 132202363 [(2411,1,2,323591399091,PrimCert.small),(54833,1,2,722975281599,PrimCert.small)]),(PrimCert.pock 52078511 [(1483,1,2,813592205651,PrimCert.small),(35117,1,2,19880018575,PrimCert.small)])),
  (24419,520,(PrimCert.pock 14270437 [(3677,1,2,53628280045,PrimCert.small),(3881,1,2,23535983021,PrimCert.small)]),(PrimCert.pock 60506652882 [(2,1,2,30253326441,PrimCert.small),(3,1,5,12467220800,PrimCert.small),(13,1,2,50694404505,PrimCert.small),(19,1,2,33258558252,PrimCert.small),(40827701,1,2,4839628086,(PrimCert.pock 408277 [(83,1,2,22838509,PrimCert.small),(4919,1,2,20035860,PrimCert.small)]))])),
  (24917,247,(PrimCert.pock 50627 [(50627,1,2,202409523,PrimCert.small)]),(PrimCert.pock 140249 [(140249,1,2,1261255965,PrimCert.small)])),
  (24977,862,(PrimCert.pock 39816233 [(4019,1,2,651066274,PrimCert.small),(9907,1,2,462614559510,PrimCert.small)]),(PrimCert.pock 1050312 [(2,3,5,257810108676,PrimCert.small),(3,1,2,45339753166,PrimCert.small),(107,1,2,348969443196,PrimCert.small),(409,1,2,455068871107,PrimCert.small)])),
  (25031,139,(PrimCert.pock 158273 [(163,1,2,23574643,PrimCert.small),(971,1,2,3365432,PrimCert.small)]),(PrimCert.pock 135851 [(135851,1,2,11075894,PrimCert.small)])),
  (25169,415,(PrimCert.pock 10058357 [(71,1,2,998353557,PrimCert.small),(141667,1,2,9166667824,PrimCert.small)]),(PrimCert.pock 156109 [(156109,1,2,5997655528,PrimCert.small)])),
  (25301,160,PrimCert.small,PrimCert.small),
  (25307,82,(PrimCert.pock 156257 [(156257,1,2,176354428,PrimCert.small)]),(PrimCert.pock 84391 [(84391,1,2,87491195,PrimCert.small)])),
  (25409,202,(PrimCert.pock 118503113 [(9187,1,2,192912928,PrimCert.small),(12899,1,2,160722499,PrimCert.small)]),(PrimCert.pock 17041 [(17041,1,2,199017876,PrimCert.small)])),
  (25469,280,(PrimCert.pock 2801691040 [(2,5,3,1400845520,PrimCert.small),(5,1,2,533990433,PrimCert.small),(17510569,1,2,1447470754,(PrimCert.pock 17510568 [(2,3,7,8755284,PrimCert.small),(3,1,2,9442242,PrimCert.small),(729607,1,2,5240105,(PrimCert.pock 7153 [(23,1,2,444587,PrimCert.small),(311,1,2,723042,PrimCert.small)]))]))]),(PrimCert.pock 20302109 [(1723,1,2,2151876399,PrimCert.small),(11783,1,2,291620788,PrimCert.small)])),
  (25577,223,(PrimCert.pock 71293 [(71293,1,2,230429905,PrimCert.small)]),(PrimCert.pock 6076243 [(1307,1,2,361856309,PrimCert.small),(4649,1,2,403084884,PrimCert.small)])),
  (25601,106,(PrimCert.pock 29863 [(29863,1,2,43107896,PrimCert.small)]),(PrimCert.pock 27691 [(27691,1,2,6052480,PrimCert.small)])),
  (25799,4150,(PrimCert.pock 295726525287550 [(2,1,7,147863262643775,PrimCert.small),(5,2,2,201442870125061,PrimCert.small),(7,2,2,79182752416319,PrimCert.small),(113,1,2,241441464755417,PrimCert.small),(1068183223,1,2,112379115362181,(PrimCert.pock 216319 [(216319,1,2,156937781,PrimCert.small)]))]),(PrimCert.pock 20101248 [(2,7,5,147863262643776,PrimCert.small),(3,2,2,229546004096529,PrimCert.small),(17449,1,2,150042058479608,PrimCert.small)])),
  (25847,37,(PrimCert.pock 44449 [(44449,1,2,413263944,PrimCert.small)]),(PrimCert.pock 32141 [(32141,1,2,375587984,PrimCert.small)])),
  (25931,436,(PrimCert.pock 31337381 [(197,1,2,24200588948,PrimCert.small),(159073,1,2,19628974389,PrimCert.small)]),(PrimCert.pock 26950147662 [(2,1,3,13475073831,PrimCert.small),(3,1,2,6171454998,PrimCert.small),(31,1,2,3404366295,PrimCert.small),(439,1,2,15615204294,PrimCert.small),(330053,1,2,13742952529,(PrimCert.pock 757 [(757,1,2,287825,PrimCert.small)]))])),
  (25997,160,PrimCert.small,PrimCert.small),
  (26111,163,PrimCert.small,PrimCert.small),
  (26249,70,(PrimCert.pock 71551 [(71551,1,2,371858807,PrimCert.small)]),(PrimCert.pock 175841 [(101,1,2,134684212,PrimCert.small),(1741,1,2,9432165,PrimCert.small)])),
  (26261,25,(PrimCert.pock 2347159 [(677,1,2,428547802,PrimCert.small),(3467,1,2,596534327,PrimCert.small)]),(PrimCert.pock 8425699 [(2531,1,2,179067377,PrimCert.small),(3329,1,2,506867909,PrimCert.small)])),
  (26681,382,(PrimCert.pock 7004381 [(67,1,2,13795992389,PrimCert.small),(104543,1,2,10259621948,PrimCert.small)]),(PrimCert.pock 11616743 [(431,1,2,11295558174,PrimCert.small),(26953,1,2,7332602322,PrimCert.small)])),
  (26699,85,(PrimCert.pock 1354417 [(173,1,2,357987862,PrimCert.small),(7829,1,2,245346630,PrimCert.small)]),(PrimCert.pock 7022903 [(2551,1,2,49681556,PrimCert.small),(2753,1,2,20204244,PrimCert.small)])),
  (26711,397,(PrimCert.pock 42835717 [(379,1,2,9743265048,PrimCert.small),(113023,1,2,11281578864,PrimCert.small)]),(PrimCert.pock 159013 [(159013,1,2,7119380776,PrimCert.small)])),
  (26729,2317,(PrimCert.pock 28534399899916 [(2,2,2,14267199949958,PrimCert.small),(53,1,2,27274681750690,PrimCert.small),(409,1,2,27221618195285,PrimCert.small),(329086127,1,2,24575783397116,(PrimCert.pock 155083 [(155083,1,2,253351033,PrimCert.small)]))]),(PrimCert.pock 28534399899918 [(2,1,3,14267199949959,PrimCert.small),(3,1,2,15180835790312,PrimCert.small),(11,1,2,16987303385129,PrimCert.small),(79,1,2,2761516510719,PrimCert.small),(5472650537,1,2,4944406030539,(PrimCert.pock 162143 [(162143,1,2,1094878782,PrimCert.small)]))])),
  (26861,163,PrimCert.small,PrimCert.small),
  (26879,142,(PrimCert.pock 31357 [(31357,1,2,39670891,PrimCert.small)]),(PrimCert.pock 12781 [(12781,1,2,4775852,PrimCert.small)])),
  (26891,232,(PrimCert.pock 96461 [(96461,1,2,326322688,PrimCert.small)]),(PrimCert.pock 158867 [(158867,1,2,344634470,PrimCert.small)])),
  (26951,43,(PrimCert.pock 196541 [(196541,1,2,148133438,PrimCert.small)]),(PrimCert.pock 132599 [(97,1,2,558000711,PrimCert.small),(1367,1,2,491690864,PrimCert.small)])),
  (27059,205,(PrimCert.pock 121729 [(41,1,2,199499134,PrimCert.small),(2969,1,2,80413079,PrimCert.small)]),(PrimCert.pock 41897 [(41897,1,2,39170432,PrimCert.small)])),
  (27107,166,PrimCert.small,PrimCert.small),
  (27239,10,(PrimCert.pock 1990609 [(101,1,2,384571013,PrimCert.small),(19709,1,2,365878959,PrimCert.small)]),(PrimCert.pock 736525332 [(2,2,2,368262666,PrimCert.small),(3,3,2,61374849,PrimCert.small),(6819679,1,2,258328998,(PrimCert.pock 6211 [(6211,1,2,5390989,PrimCert.small)]))])),
  (27281,85,(PrimCert.pock 20112161 [(2459,1,2,342347841,PrimCert.small),(8179,1,2,361873439,PrimCert.small)]),(PrimCert.pock 38287 [(38287,1,2,87630013,PrimCert.small)])),
  (27407,166,PrimCert.small,PrimCert.small),
  (27479,142,(PrimCert.pock 31219 [(31219,1,2,30092182,PrimCert.small)]),(PrimCert.pock 202687 [(157,1,2,41594421,PrimCert.small),(1291,1,2,14842827,PrimCert.small)])),
  (27527,145,(PrimCert.pock 46153 [(46153,1,2,16688805,PrimCert.small)]),(PrimCert.pock 13421 [(13421,1,2,8374532,PrimCert.small)])),
  (27539,160,(PrimCert.pock 93997 [(93997,1,2,581564,PrimCert.small)]),(PrimCert.pock 89521 [(89521,1,2,68446,PrimCert.small)])),
  (27581,133,(PrimCert.pock 205571 [(311,1,2,93485797,PrimCert.small),(661,1,2,24648502,PrimCert.small)]),(PrimCert.pock 21487 [(21487,1,2,36592394,PrimCert.small)])),
  (27689,295,(PrimCert.pock 70373 [(70373,1,2,2442059540,PrimCert.small)]),(PrimCert.pock 3761497 [(211,1,2,777950260,PrimCert.small),(17827,1,2,3249024446,PrimCert.small)])),
  (27737,292,(PrimCert.pock 90469 [(90469,1,2,1362065040,PrimCert.small)]),(PrimCert.pock 11256313 [(1787,1,2,2526850420,PrimCert.small),(6299,1,2,2687106356,PrimCert.small)])),
  (27749,400,(PrimCert.pock 961007 [(43,1,3,12862448454,PrimCert.small),(22349,1,2,2477911064,PrimCert.small)]),(PrimCert.pock 100519123 [(3863,1,2,12587058159,PrimCert.small),(26021,1,2,16008577571,PrimCert.small)])),
  (27791,157,(PrimCert.pock 30851 [(30851,1,2,9674356,PrimCert.small)]),(PrimCert.pock 53077 [(53077,1,2,2262540,PrimCert.small)]))
]

def chunk7 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (27917,163,(PrimCert.pock 4859 [(43,1,2,154645,PrimCert.small),(113,1,2,1246511,PrimCert.small)]),(PrimCert.pock 151439 [(199,1,2,445344,PrimCert.small),(761,1,2,718250,PrimCert.small)])),
  (27941,172,(PrimCert.pock 1753 [(1753,1,2,2398892,PrimCert.small)]),(PrimCert.pock 49993 [(49993,1,2,1835959,PrimCert.small)])),
  (28097,775,(PrimCert.pock 2686789439 [(11069,1,2,93839695100,PrimCert.small),(242731,1,2,75567652233,PrimCert.small)]),(PrimCert.pock 5163647 [(709,1,2,254762128184,PrimCert.small),(7283,1,2,168921923915,PrimCert.small)])),
  (28109,7,(PrimCert.pock 787363606 [(2,1,5,393681803,PrimCert.small),(31,1,2,74466944,PrimCert.small),(12699413,1,2,56134482,(PrimCert.pock 288623 [(349,1,2,8189133,PrimCert.small),(827,1,2,4670199,PrimCert.small)]))]),(PrimCert.pock 38281 [(38281,1,2,574596817,PrimCert.small)])),
  (28181,175,(PrimCert.pock 85333 [(85333,1,2,3023583,PrimCert.small)]),(PrimCert.pock 37568 [(2,6,5,2986656,PrimCert.small),(587,1,2,4151217,PrimCert.small)])),
  (28277,988,(PrimCert.pock 1952108 [(2,2,2,449225925338,PrimCert.small),(107,1,2,303430483193,PrimCert.small),(4561,1,2,99479984994,PrimCert.small)]),(PrimCert.pock 20881603 [(179,1,2,554493195194,PrimCert.small),(116657,1,2,511580073027,PrimCert.small)])),
  (28307,583,(PrimCert.pock 97083343306 [(2,1,2,48541671653,PrimCert.small),(11821,1,2,71183345128,PrimCert.small),(4106393,1,2,96676958693,(PrimCert.pock 2203 [(2203,1,2,2669783,PrimCert.small)]))]),(PrimCert.pock 17250061 [(157,1,2,79588613869,PrimCert.small),(109873,1,2,80582280345,PrimCert.small)])),
  (28349,55,(PrimCert.pock 33629 [(33629,1,2,127110573,PrimCert.small)]),(PrimCert.pock 138451 [(138451,1,2,195021633,PrimCert.small)])),
  (28409,1105,(PrimCert.pock 172613219 [(773,1,2,741794840264,PrimCert.small),(223303,1,2,1256866644792,PrimCert.small)]),(PrimCert.pock 2394499873 [(42281,1,2,638305998415,PrimCert.small),(56633,1,2,1416435918225,PrimCert.small)])),
  (28547,55,(PrimCert.pock 142159 [(142159,1,2,464690553,PrimCert.small)]),(PrimCert.pock 119299 [(119299,1,2,603318023,PrimCert.small)])),
  (28571,169,PrimCert.small,PrimCert.small),
  (28619,817,(PrimCert.pock 408154877716 [(2,2,2,204077438858,PrimCert.small),(1087,1,2,345438336080,PrimCert.small),(93871867,1,2,63280319418,(PrimCert.pock 1422301 [(587,1,2,28580711,PrimCert.small),(2423,1,2,90057248,PrimCert.small)]))]),(PrimCert.pock 2634311 [(89,1,2,356845803101,PrimCert.small),(29599,1,2,69892023248,PrimCert.small)])),
  (28661,145,(PrimCert.pock 28033 [(17,2,2,30262758,PrimCert.small),(97,1,2,35190081,PrimCert.small)]),(PrimCert.pock 11287 [(11287,1,2,15384320,PrimCert.small)])),
  (28751,175,(PrimCert.pock 70241 [(70241,1,2,2433891,PrimCert.small)]),(PrimCert.pock 32519 [(31,1,2,2202662,PrimCert.small),(1049,1,2,998711,PrimCert.small)])),
  (29021,142,(PrimCert.pock 7844659 [(2477,1,2,49896991,PrimCert.small),(3167,1,2,8684736,PrimCert.small)]),(PrimCert.pock 65536 [(2,16,5,39223296,PrimCert.small)])),
  (29129,172,PrimCert.small,PrimCert.small),
  (29207,322,(PrimCert.pock 110936477 [(1783,1,2,3687618506,PrimCert.small),(62219,1,2,4685856997,PrimCert.small)]),(PrimCert.pock 937597 [(239,1,2,265931962,PrimCert.small),(3923,1,2,2948975582,PrimCert.small)])),
  (29387,127,(PrimCert.pock 193159 [(419,1,2,97291398,PrimCert.small),(461,1,2,31535775,PrimCert.small)]),(PrimCert.pock 47713 [(47713,1,2,130908021,PrimCert.small)])),
  (29399,445,(PrimCert.pock 44429263 [(1811,1,2,10798974242,PrimCert.small),(24533,1,2,27006826425,PrimCert.small)]),(PrimCert.pock 3682301 [(7,2,2,3763296509,PrimCert.small),(75149,1,2,12669964256,PrimCert.small)])),
  (29567,172,PrimCert.small,PrimCert.small),
  (29669,397,(PrimCert.pock 69358661 [(5479,1,2,10465875284,PrimCert.small),(12659,1,2,255465246,PrimCert.small)]),(PrimCert.pock 43303291 [(5261,1,2,13214249464,PrimCert.small),(8231,1,2,1526355080,PrimCert.small)])),
  (29759,175,(PrimCert.pock 75013 [(75013,1,2,438493,PrimCert.small)]),(PrimCert.pock 20837 [(67,1,2,37322,PrimCert.small),(311,1,2,74213,PrimCert.small)])),
  (29879,175,(PrimCert.pock 55669 [(179,1,2,414870,PrimCert.small),(311,1,2,218698,PrimCert.small)]),(PrimCert.pock 2017 [(2017,1,2,474361,PrimCert.small)])),
  (30011,175,(PrimCert.pock 37717 [(37717,1,2,306751,PrimCert.small)]),(PrimCert.pock 10477 [(10477,1,2,105611,PrimCert.small)])),
  (30089,37,(PrimCert.pock 77261 [(77261,1,2,252574362,PrimCert.small)]),(PrimCert.pock 2924959 [(317,1,2,593613847,PrimCert.small),(9227,1,2,219349739,PrimCert.small)])),
  (30137,142,(PrimCert.pock 13681 [(13681,1,2,74303499,PrimCert.small)]),(PrimCert.pock 1776087 [(3,5,2,4715580,PrimCert.small),(7309,1,2,17153601,PrimCert.small)])),
  (30269,367,(PrimCert.pock 4330237 [(2063,1,2,6034962859,PrimCert.small),(2099,1,2,6630431580,PrimCert.small)]),(PrimCert.pock 3362176 [(2,7,7,5451768384,PrimCert.small),(26267,1,2,6012957878,PrimCert.small)])),
  (30389,3535,(PrimCert.pock 605105203 [(18253,1,2,98330693699986,PrimCert.small),(33151,1,2,72102840709502,PrimCert.small)]),(PrimCert.pock 1287764081 [(5399,1,2,128537980406373,PrimCert.small),(238519,1,2,60467804212430,PrimCert.small)])),
  (30467,181,(PrimCert.pock 5262616 [(2,3,3,2631308,PrimCert.small),(657827,1,2,144464,(PrimCert.pock 25301 [(25301,1,2,560239,PrimCert.small)]))]),(PrimCert.pock 5381 [(5381,1,2,4986613,PrimCert.small)])),
  (30491,175,PrimCert.small,PrimCert.small),
  (30557,175,PrimCert.small,PrimCert.small),
  (30839,127,(PrimCert.pock 76031 [(76031,1,2,131074954,PrimCert.small)]),(PrimCert.pock 353569 [(131,1,2,180261347,PrimCert.small),(2699,1,2,26790610,PrimCert.small)])),
  (30851,1318,(PrimCert.pock 2348593 [(13,3,3,807660083519,PrimCert.small),(1069,1,2,2875099556543,PrimCert.small)]),(PrimCert.pock 2800504 [(2,3,17,1455683775924,PrimCert.small),(7,1,5,1762668472156,PrimCert.small),(43,1,2,52116580594,PrimCert.small),(1163,1,2,1830426983436,PrimCert.small)])),
  (30869,112,(PrimCert.pock 5996531 [(1453,1,2,81976562,PrimCert.small),(4127,1,2,168841787,PrimCert.small)]),(PrimCert.pock 55967623 [(4177,1,2,5509567,PrimCert.small),(13399,1,2,266541470,PrimCert.small)])),
  (31079,355,(PrimCert.pock 2236909 [(37,1,2,29203866,PrimCert.small),(60457,1,2,901055604,PrimCert.small)]),(PrimCert.pock 22094959 [(827,1,2,7446552500,PrimCert.small),(26717,1,2,2608436570,PrimCert.small)])),
  (31121,292,(PrimCert.pock 3574957 [(149,1,2,2013249288,PrimCert.small),(23993,1,2,2492356590,PrimCert.small)]),(PrimCert.pock 265099 [(179,1,2,316981336,PrimCert.small),(1481,1,2,1326102129,PrimCert.small)])),
  (31151,178,(PrimCert.pock 1597 [(1597,1,2,218585,PrimCert.small)]),(PrimCert.pock 23689 [(23689,1,2,106974,PrimCert.small)])),
  (31181,175,(PrimCert.pock 30931 [(30931,1,2,124571,PrimCert.small)]),(PrimCert.pock 11456 [(2,6,5,154656,PrimCert.small),(179,1,2,83887,PrimCert.small)])),
  (31247,3085,(PrimCert.pock 30560336 [(2,4,3,44991889309784,PrimCert.small),(383,1,2,21726839233384,PrimCert.small),(4987,1,2,84926859832955,PrimCert.small)]),(PrimCert.pock 66555557 [(1483,1,2,54399241449203,PrimCert.small),(44879,1,2,62657027664146,PrimCert.small)])),
  (31319,3817,(PrimCert.pock 19996852 [(2,2,2,105679193476358,PrimCert.small),(947,1,2,16380389536315,PrimCert.small),(5279,1,2,101883909571496,PrimCert.small)]),(PrimCert.pock 42156489 [(3,1,2,184006241379697,PrimCert.small),(271,1,2,66764253684102,PrimCert.small),(51853,1,2,80011750503662,PrimCert.small)])),
  (31391,178,PrimCert.small,PrimCert.small),
  (31511,298,(PrimCert.pock 103699 [(103699,1,2,3187445934,PrimCert.small)]),(PrimCert.pock 122609 [(122609,1,2,156707490,PrimCert.small)])),
  (31541,214,(PrimCert.pock 1516457 [(211,1,2,153564210,PrimCert.small),(7187,1,2,134785858,PrimCert.small)]),(PrimCert.pock 26879 [(26879,1,2,196803374,PrimCert.small)])),
  (31721,532,(PrimCert.pock 3504617 [(911,1,2,48103512580,PrimCert.small),(3847,1,2,49164847187,PrimCert.small)]),(PrimCert.pock 89961821 [(457,1,2,29294489579,PrimCert.small),(196853,1,2,48526432682,PrimCert.small)])),
  (31727,178,PrimCert.small,PrimCert.small),
  (31769,262,(PrimCert.pock 5353409 [(163,1,2,1040785260,PrimCert.small),(32843,1,2,705276604,PrimCert.small)]),(PrimCert.pock 153959 [(13,2,2,873168976,PrimCert.small),(911,1,2,898929269,PrimCert.small)]))
]

def chunk8 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (31847,232,(PrimCert.pock 135671 [(135671,1,2,48140620,PrimCert.small)]),(PrimCert.pock 26832709 [(2393,1,2,202701443,PrimCert.small),(11213,1,2,14655009,PrimCert.small)])),
  (32027,1390,(PrimCert.pock 3610277406718 [(2,1,7,1805138703359,PrimCert.small),(213737,1,2,39906461656,PrimCert.small),(8445607,1,2,1498136820533,(PrimCert.pock 8329 [(8329,1,2,4139273,PrimCert.small)]))]),(PrimCert.pock 5621760 [(2,11,7,1805138703360,PrimCert.small),(3,2,5,1451299506159,PrimCert.small),(5,1,2,1805167372681,PrimCert.small),(61,1,2,1804711160067,PrimCert.small)])),
  (32057,181,(PrimCert.pock 17707 [(17707,1,2,130681,PrimCert.small)]),(PrimCert.pock 82633 [(82633,1,2,181006,PrimCert.small)])),
  (32117,388,(PrimCert.pock 14024954716 [(2,2,2,7012477358,PrimCert.small),(3506238679,1,2,6544978868,(PrimCert.pock 1185341 [(263,1,2,469762290,PrimCert.small),(4507,1,2,375642503,PrimCert.small)]))]),(PrimCert.pock 159763 [(159763,1,2,5447092396,PrimCert.small)])),
  (32141,7,(PrimCert.pock 102989647 [(4129,1,2,803805651,PrimCert.small),(24943,1,2,90768900,PrimCert.small)]),(PrimCert.pock 3901123 [(281,1,2,378901454,PrimCert.small),(13883,1,2,195967970,PrimCert.small)])),
  (32189,160,(PrimCert.pock 15287 [(15287,1,2,25758204,PrimCert.small)]),(PrimCert.pock 10177 [(10177,1,2,38545860,PrimCert.small)])),
  (32297,97,(PrimCert.pock 112901 [(112901,1,2,308567997,PrimCert.small)]),(PrimCert.pock 116881 [(116881,1,2,44518421,PrimCert.small)])),
  (32321,178,(PrimCert.pock 202973 [(202973,1,2,135316,PrimCert.small)]),(PrimCert.pock 33829 [(33829,1,2,94771,PrimCert.small)])),
  (32369,352,(PrimCert.pock 1657171 [(829,1,2,6501279166,PrimCert.small),(1999,1,2,2456267025,PrimCert.small)]),(PrimCert.pock 8378656578 [(2,1,2,4189328289,PrimCert.small),(3,3,2,264637083,PrimCert.small),(443,1,2,1110142934,PrimCert.small),(350249,1,2,456948635,(PrimCert.pock 43781 [(43781,1,2,269211,PrimCert.small)]))])),
  (32411,265,(PrimCert.pock 1521169 [(13,2,2,403943534,PrimCert.small),(9001,1,2,373253404,PrimCert.small)]),(PrimCert.pock 830371 [(347,1,2,1380464531,PrimCert.small),(2393,1,2,147682965,PrimCert.small)])),
  (32441,1438,(PrimCert.pock 614486113 [(20773,1,2,1943712180142,PrimCert.small),(29581,1,2,928837754698,PrimCert.small)]),(PrimCert.pock 12121297 [(19,2,2,246262946909,PrimCert.small),(33577,1,2,1210621660803,PrimCert.small)])),
  (32531,199,(PrimCert.pock 221173 [(221173,1,2,20778062,PrimCert.small)]),(PrimCert.pock 29403 [(3,5,2,25281910,PrimCert.small),(11,2,2,19879393,PrimCert.small)])),
  (32561,592,(PrimCert.pock 7218737 [(37,2,3,75556723216,PrimCert.small),(5273,1,2,40268646718,PrimCert.small)]),(PrimCert.pock 251398801 [(11149,1,2,80224133639,PrimCert.small),(22549,1,2,65871576168,PrimCert.small)])),
  (32609,112,(PrimCert.pock 402604336 [(2,4,3,201302168,PrimCert.small),(17,1,2,147651167,PrimCert.small),(1480163,1,2,263971998,(PrimCert.pock 3719 [(3719,1,2,767291,PrimCert.small)]))]),(PrimCert.pock 86137 [(86137,1,2,228560856,PrimCert.small)])),
  (32717,76,(PrimCert.pock 120889 [(120889,1,2,185546596,PrimCert.small)]),(PrimCert.pock 168247 [(168247,1,2,695513565,PrimCert.small)])),
  (32801,175,(PrimCert.pock 13529 [(83,1,2,3046986,PrimCert.small),(163,1,2,3604803,PrimCert.small)]),(PrimCert.pock 10961 [(97,1,2,2610024,PrimCert.small),(113,1,2,3244665,PrimCert.small)])),
  (32831,223,(PrimCert.pock 117701 [(117701,1,2,250566712,PrimCert.small)]),(PrimCert.pock 3399317 [(587,1,2,155157436,PrimCert.small),(5791,1,2,119180084,PrimCert.small)])),
  (32909,595,(PrimCert.pock 103115486050 [(2,1,2,51557743025,PrimCert.small),(5,2,2,51124304688,PrimCert.small),(2062309721,1,2,7745131179,(PrimCert.pock 72311 [(167,1,2,339052863,PrimCert.small),(433,1,2,1116899816,PrimCert.small)]))]),(PrimCert.pock 103115486052 [(2,2,2,51557743026,PrimCert.small),(3,5,2,2182180502,PrimCert.small),(106085891,1,2,81374341178,(PrimCert.pock 461243 [(379,1,2,19821519,PrimCert.small),(1217,1,2,6445399,PrimCert.small)]))])),
  (32939,142,(PrimCert.pock 19259 [(19259,1,2,140266335,PrimCert.small)]),(PrimCert.pock 212501 [(212501,1,2,33000284,PrimCert.small)])),
  (32969,1762,(PrimCert.pock 10730803 [(571,1,2,2957212553340,PrimCert.small),(18793,1,2,6201240276312,PrimCert.small)]),(PrimCert.pock 5009388 [(2,2,2,4717593653694,PrimCert.small),(3,1,2,3144052814751,PrimCert.small),(19,1,2,4173332835207,PrimCert.small),(127,1,2,8555470436959,PrimCert.small),(173,1,2,1312793212353,PrimCert.small)])),
  (33071,184,(PrimCert.pock 5927 [(5927,1,2,420532,PrimCert.small)]),(PrimCert.pock 61641 [(3,4,3,143103,PrimCert.small),(761,1,2,422323,PrimCert.small)])),
  (33149,1540,(PrimCert.pock 11887724089 [(49121,1,2,1212776368316,PrimCert.small),(242009,1,2,2192081755227,PrimCert.small)]),(PrimCert.pock 29399747747 [(136973,1,2,283133952606,PrimCert.small),(214639,1,2,1975455852151,PrimCert.small)])),
  (33179,145,(PrimCert.pock 7385993 [(1933,1,2,144483865,PrimCert.small),(3821,1,2,114428512,PrimCert.small)]),(PrimCert.pock 147719862 [(2,1,3,73859931,PrimCert.small),(3,4,2,59791662,PrimCert.small),(911851,1,2,147607294,(PrimCert.pock 6079 [(6079,1,2,322618,PrimCert.small)]))])),
  (33287,163,(PrimCert.pock 99409 [(99409,1,2,24535717,PrimCert.small)]),(PrimCert.pock 42417 [(3,3,3,18764980,PrimCert.small),(1571,1,2,29013901,PrimCert.small)])),
  (33329,667,(PrimCert.pock 613366 [(2,1,2,84690817133,PrimCert.small),(13,1,2,51084482282,PrimCert.small),(31,1,2,82136023632,PrimCert.small),(761,1,2,101647934759,PrimCert.small)]),(PrimCert.pock 183313457 [(6197,1,2,19520029418,PrimCert.small),(29581,1,2,39274237110,PrimCert.small)])),
  (33347,1048,(PrimCert.pock 1134133412896 [(2,5,3,567066706448,PrimCert.small),(11,1,2,894811426563,PrimCert.small),(631,1,2,511511666204,PrimCert.small),(5106133,1,2,4423899578,(PrimCert.pock 47279 [(47279,1,2,2006612,PrimCert.small)]))]),(PrimCert.pock 1044321743 [(6917,1,2,95481858014,PrimCert.small),(150979,1,2,1114410015146,PrimCert.small)])),
  (33587,37,(PrimCert.pock 1996153 [(149,1,2,1010778214,PrimCert.small),(13397,1,2,186514715,PrimCert.small)]),(PrimCert.pock 65111 [(65111,1,2,871432447,PrimCert.small)])),
  (33599,100,(PrimCert.pock 150517 [(150517,1,2,543260830,PrimCert.small)]),(PrimCert.pock 1019987 [(83,1,2,117744228,PrimCert.small),(12289,1,2,417796310,PrimCert.small)])),
  (33617,175,(PrimCert.pock 73379 [(73379,1,2,646962,PrimCert.small)]),(PrimCert.pock 3391 [(3391,1,2,2167534,PrimCert.small)])),
  (33749,175,(PrimCert.pock 4153 [(4153,1,2,2253433,PrimCert.small)]),(PrimCert.pock 4621 [(4621,1,2,343788,PrimCert.small)])),
  (33767,3835,(PrimCert.pock 128478613 [(29,1,2,97624724016103,PrimCert.small),(73,1,2,189331143452542,PrimCert.small),(60689,1,2,61021903754270,PrimCert.small)]),(PrimCert.pock 43611200 [(2,6,7,107655184840800,PrimCert.small),(5,2,2,98156200237510,PrimCert.small),(97,1,2,120382582192672,PrimCert.small),(281,1,2,210295798616962,PrimCert.small)])),
  (33809,280,(PrimCert.pock 151091 [(151091,1,2,25069934,PrimCert.small)]),(PrimCert.pock 5813911 [(131,1,2,1410568146,PrimCert.small),(44381,1,2,1266450259,PrimCert.small)])),
  (33827,226,(PrimCert.pock 125117 [(125117,1,2,265886843,PrimCert.small)]),(PrimCert.pock 19683 [(3,9,2,203659844,PrimCert.small)])),
  (34031,553,(PrimCert.pock 392889797 [(13487,1,2,67443689129,PrimCert.small),(29131,1,2,16238000651,PrimCert.small)]),(PrimCert.pock 39330821 [(1151,1,2,18919998978,PrimCert.small),(34171,1,2,14774417207,PrimCert.small)])),
  (34127,187,(PrimCert.pock 1091 [(1091,1,2,562807,PrimCert.small)]),(PrimCert.pock 7387 [(83,1,2,582761,PrimCert.small),(89,1,2,1391,PrimCert.small)])),
  (34157,3091,(PrimCert.pock 47350709 [(7,2,2,47664127693324,PrimCert.small),(67,1,2,78035911133773,PrimCert.small),(14423,1,2,70396349426847,PrimCert.small)]),(PrimCert.pock 5270572283 [(33629,1,2,27704025722754,PrimCert.small),(156727,1,2,63982076434552,PrimCert.small)])),
  (34211,217,(PrimCert.pock 28109 [(28109,1,2,106512139,PrimCert.small)]),(PrimCert.pock 747041 [(719,1,2,35516476,PrimCert.small),(1039,1,2,111598602,PrimCert.small)])),
  (34259,3835,(PrimCert.pock 15836770 [(2,1,17,107647965620495,PrimCert.small),(5,1,2,156859587063827,PrimCert.small),(739,1,2,53938693882958,PrimCert.small),(2143,1,2,126548685307758,PrimCert.small)]),(PrimCert.pock 1148318459 [(8461,1,2,14346160663446,PrimCert.small),(135719,1,2,75041310651213,PrimCert.small)])),
  (34301,175,(PrimCert.pock 38609 [(38609,1,2,1082070,PrimCert.small)]),(PrimCert.pock 70381 [(70381,1,2,10243814,PrimCert.small)])),
  (34367,193,(PrimCert.pock 22819 [(19,1,2,1730656,PrimCert.small),(1201,1,2,4324822,PrimCert.small)]),(PrimCert.pock 153817 [(153817,1,2,993893,PrimCert.small)])),
  (34469,190,(PrimCert.pock 17275 [(5,2,2,1693155,PrimCert.small),(691,1,2,920352,PrimCert.small)]),(PrimCert.pock 2048 [(2,11,5,1330176,PrimCert.small)])),
  (34499,307,(PrimCert.pock 2676209 [(593,1,2,3558742526,PrimCert.small),(4513,1,2,2894243548,PrimCert.small)]),(PrimCert.pock 4020341 [(13,2,2,2383483206,PrimCert.small),(23789,1,2,175310485,PrimCert.small)])),
  (34511,139,(PrimCert.pock 44699 [(44699,1,2,68376912,PrimCert.small)]),(PrimCert.pock 45781 [(17,1,2,28840159,PrimCert.small),(2693,1,2,43507442,PrimCert.small)])),
  (34589,1645,(PrimCert.pock 5757820 [(2,2,2,3568285151870,PrimCert.small),(5,1,2,4198380933109,PrimCert.small),(23,1,2,6195072325112,PrimCert.small),(12517,1,2,1980754613507,PrimCert.small)]),(PrimCert.pock 4983033 [(3,1,3,1223265335544,PrimCert.small),(11,1,2,4019795138023,PrimCert.small),(31,1,2,2077103095522,PrimCert.small),(4871,1,2,639744192720,PrimCert.small)])),
  (34649,322,(PrimCert.pock 150827 [(150827,1,2,2007480640,PrimCert.small)]),(PrimCert.pock 5593699 [(97,1,2,1975557201,PrimCert.small),(57667,1,2,3572860163,PrimCert.small)])),
  (34757,232,(PrimCert.pock 5593088 [(2,11,3,181775360,PrimCert.small),(2731,1,2,310247924,PrimCert.small)]),(PrimCert.pock 60591787 [(4909,1,2,311035607,PrimCert.small),(12343,1,2,32510919,PrimCert.small)])),
  (34841,169,(PrimCert.pock 8819 [(8819,1,2,12594249,PrimCert.small)]),(PrimCert.pock 14771 [(14771,1,2,31321753,PrimCert.small)])),
  (34847,4075,(PrimCert.pock 29370733 [(7,1,2,128104518288622,PrimCert.small),(31,1,2,103166018882294,PrimCert.small),(135349,1,2,133615212278546,PrimCert.small)]),(PrimCert.pock 18428080 [(2,4,7,137295341764680,PrimCert.small),(5,1,2,117741188119549,PrimCert.small),(11,1,2,181400080257274,PrimCert.small),(43,1,2,223180293064600,PrimCert.small),(487,1,2,177032190920515,PrimCert.small)])),
  (34961,208,(PrimCert.pock 187337 [(187337,1,2,59142210,PrimCert.small)]),(PrimCert.pock 9599 [(29,1,2,63025157,PrimCert.small),(331,1,2,8630565,PrimCert.small)])),
  (35051,304,(PrimCert.pock 60679 [(60679,1,2,2479418030,PrimCert.small)]),(PrimCert.pock 12187939 [(1151,1,2,2916030454,PrimCert.small),(10589,1,2,130096592,PrimCert.small)])),
  (35081,4,(PrimCert.pock 119653 [(119653,1,2,524863894,PrimCert.small)]),(PrimCert.pock 49921 [(49921,1,2,1051920443,PrimCert.small)])),
  (35279,475,(PrimCert.pock 32063363 [(233,1,2,6995517441,PrimCert.small),(241,1,2,14089241851,PrimCert.small),(571,1,2,871554143,PrimCert.small)]),(PrimCert.pock 36231600192 [(2,6,5,18115800096,PrimCert.small),(3,1,2,31375588032,PrimCert.small),(188706251,1,2,18485411209,(PrimCert.pock 865625 [(5,5,7,33804326,PrimCert.small),(277,1,2,107041838,PrimCert.small)]))])),
  (35447,340,(PrimCert.pock 4260281 [(101,1,2,3938644369,PrimCert.small),(42181,1,2,4394134207,PrimCert.small)]),(PrimCert.pock 2216875 [(5,4,2,4869359179,PrimCert.small),(3547,1,2,5946947596,PrimCert.small)])),
  (35507,163,(PrimCert.pock 61547 [(61547,1,2,7129525,PrimCert.small)]),(PrimCert.pock 175193 [(41,1,2,67118484,PrimCert.small),(4273,1,2,48870564,PrimCert.small)])),
  (35531,187,(PrimCert.pock 2873 [(13,2,3,140275,PrimCert.small),(17,1,2,315654,PrimCert.small)]),(PrimCert.pock 823 [(823,1,2,304063,PrimCert.small)])),
  (35591,271,(PrimCert.pock 241589 [(241589,1,2,625060824,PrimCert.small)]),(PrimCert.pock 5685011 [(2179,1,2,819587048,PrimCert.small),(2609,1,2,1254426954,PrimCert.small)])),
  (35729,667,(PrimCert.pock 6400027 [(79,1,2,15577681154,PrimCert.small),(81013,1,2,41239358624,PrimCert.small)]),(PrimCert.pock 167411906268 [(2,2,2,83705953134,PrimCert.small),(3,1,3,10635243131,PrimCert.small),(13950992189,1,2,71584431716,(PrimCert.pock 7436563 [(1097,1,2,3933749429,PrimCert.small),(6779,1,2,131079214,PrimCert.small)]))])),
  (35801,133,(PrimCert.pock 20611 [(20611,1,2,263892746,PrimCert.small)]),(PrimCert.pock 97807 [(47,1,2,317941298,PrimCert.small),(2081,1,2,65960340,PrimCert.small)]))
]

def chunk9 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (35837,2317,(PrimCert.pock 6431917 [(443,1,2,4206656686175,PrimCert.small),(14519,1,2,14088716844511,PrimCert.small)]),(PrimCert.pock 459835991 [(6197,1,2,6513794853437,PrimCert.small),(74203,1,2,7387710846323,PrimCert.small)])),
  (35897,220,(PrimCert.pock 156325228 [(2,2,2,78162614,PrimCert.small),(39081307,1,2,10421682,(PrimCert.pock 53831 [(53831,1,2,2257303,PrimCert.small)]))]),(PrimCert.pock 1736947 [(223,1,2,139090860,PrimCert.small),(7789,1,2,132001483,PrimCert.small)])),
  (36011,196,(PrimCert.pock 22247 [(22247,1,2,60156,PrimCert.small)]),(PrimCert.pock 12203 [(12203,1,2,4332824,PrimCert.small)])),
  (36107,190,PrimCert.small,PrimCert.small),
  (36341,175,(PrimCert.pock 6709 [(6709,1,2,21896710,PrimCert.small)]),(PrimCert.pock 170171 [(379,1,2,3768498,PrimCert.small),(449,1,2,15909434,PrimCert.small)])),
  (36467,205,(PrimCert.pock 101617 [(307,1,2,22688619,PrimCert.small),(331,1,2,23034663,PrimCert.small)]),(PrimCert.pock 1029719 [(197,1,2,29308510,PrimCert.small),(5227,1,2,11202482,PrimCert.small)])),
  (36527,2176,(PrimCert.pock 22389344 [(2,5,3,11037711503888,PrimCert.small),(457,1,2,14967411628828,PrimCert.small),(1531,1,2,9558716176665,PrimCert.small)]),(PrimCert.pock 785658161 [(17327,1,2,15750712302063,PrimCert.small),(45343,1,2,4086337806796,PrimCert.small)])),
  (36779,70,(PrimCert.pock 65693 [(179,1,2,720952662,PrimCert.small),(367,1,2,787132123,PrimCert.small)]),(PrimCert.pock 48357 [(3,5,2,983567855,PrimCert.small),(199,1,2,178385082,PrimCert.small)])),
  (36791,196,(PrimCert.pock 18863 [(13,1,2,1205770,PrimCert.small),(1451,1,2,2269279,PrimCert.small)]),(PrimCert.pock 1889 [(1889,1,2,1146468,PrimCert.small)])),
  (36899,325,(PrimCert.pock 87793 [(87793,1,2,2663281195,PrimCert.small)]),(PrimCert.pock 117127 [(117127,1,2,489334183,PrimCert.small)])),
  (36929,190,(PrimCert.pock 68743 [(68743,1,2,357491,PrimCert.small)]),(PrimCert.pock 28643 [(28643,1,2,662327,PrimCert.small)])),
  (37019,220,(PrimCert.pock 175037 [(113,1,2,950172,PrimCert.small),(1549,1,2,107434098,PrimCert.small)]),(PrimCert.pock 21587897 [(2749,1,2,56888010,PrimCert.small),(7853,1,2,21580023,PrimCert.small)])),
  (37199,2257,(PrimCert.pock 134579563 [(1753,1,2,18190175609121,PrimCert.small),(76771,1,2,6950939350161,PrimCert.small)]),(PrimCert.pock 8569621 [(761,1,2,18277132642035,PrimCert.small),(11261,1,2,11871981444063,PrimCert.small)])),
  (37307,193,PrimCert.small,PrimCert.small),
  (37337,937,(PrimCert.pock 43837603 [(773,1,2,285224563475,PrimCert.small),(56711,1,2,257789095498,PrimCert.small)]),(PrimCert.pock 1454037367 [(37181,1,2,210548460137,PrimCert.small),(39107,1,2,154117877335,PrimCert.small)])),
  (37361,187,(PrimCert.pock 114437 [(19,2,2,66318,PrimCert.small),(317,1,2,4479593,PrimCert.small)]),(PrimCert.pock 4721 [(4721,1,2,5427753,PrimCert.small)])),
  (37547,181,(PrimCert.pock 124489 [(124489,1,2,735680,PrimCert.small)]),(PrimCert.pock 19379 [(19379,1,2,19775924,PrimCert.small)])),
  (37571,292,(PrimCert.pock 3921763 [(1901,1,2,1048710763,PrimCert.small),(2063,1,2,2115519541,PrimCert.small)]),(PrimCert.pock 72169 [(72169,1,2,1837432328,PrimCert.small)])),
  (37589,2632,(PrimCert.pock 319154921 [(1321,1,2,21407344490914,PrimCert.small),(241601,1,2,45222232563308,PrimCert.small)]),(PrimCert.pock 475259069 [(373,1,2,12334241022242,PrimCert.small),(787,1,2,36146799057719,PrimCert.small),(1619,1,2,41340863395350,PrimCert.small)])),
  (37691,286,(PrimCert.pock 138059 [(138059,1,2,819001674,PrimCert.small)]),(PrimCert.pock 92737 [(92737,1,2,676312653,PrimCert.small)])),
  (37781,199,(PrimCert.pock 53429 [(23,2,2,703507,PrimCert.small),(101,1,2,1049103,PrimCert.small)]),(PrimCert.pock 5521 [(5521,1,2,183065,PrimCert.small)])),
  (37811,190,(PrimCert.pock 292771 [(19,2,2,1800366,PrimCert.small),(811,1,2,2047267,PrimCert.small)]),(PrimCert.pock 30497 [(30497,1,2,1967551,PrimCert.small)])),
  (37991,136,(PrimCert.pock 202157 [(113,1,2,121817083,PrimCert.small),(1789,1,2,69578049,PrimCert.small)]),(PrimCert.pock 3726031 [(1033,1,2,360137484,PrimCert.small),(3607,1,2,315641598,PrimCert.small)])),
  (38237,241,(PrimCert.pock 1538221 [(19,2,2,301819788,PrimCert.small),(4261,1,2,179325818,PrimCert.small)]),(PrimCert.pock 20089 [(20089,1,2,199182235,PrimCert.small)])),
  (38327,193,(PrimCert.pock 1303 [(1303,1,2,954909,PrimCert.small)]),(PrimCert.pock 4967 [(4967,1,2,910980,PrimCert.small)])),
  (38447,265,(PrimCert.pock 14850611 [(2539,1,2,406383218,PrimCert.small),(5849,1,2,164227709,PrimCert.small)]),(PrimCert.pock 6732277 [(373,1,2,202710481,PrimCert.small),(18049,1,2,529667807,PrimCert.small)])),
  (38459,160,(PrimCert.pock 4133851 [(433,1,2,20574044,PrimCert.small),(9547,1,2,24666452,PrimCert.small)]),(PrimCert.pock 64541 [(233,1,2,138386529,PrimCert.small),(277,1,2,139729118,PrimCert.small)])),
  (38567,190,(PrimCert.pock 7477 [(7477,1,2,996474,PrimCert.small)]),(PrimCert.pock 50719 [(67,1,2,786280,PrimCert.small),(757,1,2,5255842,PrimCert.small)])),
  (38609,352,(PrimCert.pock 161471 [(161471,1,2,2400723149,PrimCert.small)]),(PrimCert.pock 16610131 [(211,1,2,1374977929,PrimCert.small),(78721,1,2,2918311929,PrimCert.small)])),
  (38651,265,(PrimCert.pock 225547 [(7,2,3,967017676,PrimCert.small),(4603,1,2,145978259,PrimCert.small)]),(PrimCert.pock 996917742 [(2,1,3,498458871,PrimCert.small),(3,2,2,736980365,PrimCert.small),(127,1,2,644578552,PrimCert.small),(436097,1,2,829626808,(PrimCert.pock 3407 [(3407,1,2,84323,PrimCert.small)]))])),
  (38669,202,(PrimCert.pock 73523 [(73523,1,2,2892352,PrimCert.small)]),(PrimCert.pock 18089 [(18089,1,2,1901402,PrimCert.small)])),
  (38711,196,PrimCert.small,PrimCert.small),
  (38747,298,(PrimCert.pock 652867 [(181,1,2,1104018114,PrimCert.small),(3607,1,2,805025960,PrimCert.small)]),(PrimCert.pock 1593959 [(1117,1,2,2022916698,PrimCert.small),(1427,1,2,2192303317,PrimCert.small)])),
  (38921,1,(PrimCert.pock 1236544 [(2,6,3,757383200,PrimCert.small),(139,2,2,222752171,PrimCert.small)]),(PrimCert.pock 120737 [(120737,1,2,601315901,PrimCert.small)])),
  (39041,1219,(PrimCert.pock 3754609 [(19,1,2,1330374733064,PrimCert.small),(73,1,2,1735712198073,PrimCert.small),(2707,1,2,778071719346,PrimCert.small)]),(PrimCert.pock 572015707 [(13063,1,2,525126653544,PrimCert.small),(43789,1,2,191444780716,PrimCert.small)])),
  (39161,142,(PrimCert.pock 248887 [(248887,1,2,154419341,PrimCert.small)]),(PrimCert.pock 71947 [(71947,1,2,247736853,PrimCert.small)])),
  (39227,256,(PrimCert.pock 212581 [(47,1,2,445124168,PrimCert.small),(4523,1,2,436237159,PrimCert.small)]),(PrimCert.pock 107713 [(107713,1,2,688319665,PrimCert.small)])),
  (39239,37,(PrimCert.pock 68501 [(68501,1,2,457224636,PrimCert.small)]),(PrimCert.pock 1434136938 [(2,1,2,717068469,PrimCert.small),(3,1,2,1158067117,PrimCert.small),(13,1,2,353651936,PrimCert.small),(18386371,1,2,882306252,(PrimCert.pock 4751 [(4751,1,2,10193526,PrimCert.small)]))])),
  (39341,10,(PrimCert.pock 1539856090 [(2,1,2,769928045,PrimCert.small),(5,1,2,1302811105,PrimCert.small),(17,1,2,151536710,PrimCert.small),(9057977,1,2,1131299720,(PrimCert.pock 39043 [(39043,1,2,305104,PrimCert.small)]))]),(PrimCert.pock 716879 [(757,1,2,458464506,PrimCert.small),(947,1,2,631975952,PrimCert.small)])),
  (39371,160,(PrimCert.pock 948203 [(887,1,2,125058335,PrimCert.small),(1069,1,2,159721058,PrimCert.small)]),(PrimCert.pock 130069 [(130069,1,2,70105013,PrimCert.small)])),
  (39509,3235,(PrimCert.pock 15693965 [(5,1,2,76512078709036,PrimCert.small),(7,3,2,37637636747428,PrimCert.small),(9151,1,2,103693531042763,PrimCert.small)]),(PrimCert.pock 364666969 [(4051,1,2,32324097996103,PrimCert.small),(90019,1,2,41054437051282,PrimCert.small)]))
]

def chunk10 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (39827,2473,(PrimCert.pock 368267279 [(3851,1,2,17109439105819,PrimCert.small),(95629,1,2,17554179153171,PrimCert.small)]),(PrimCert.pock 7341567 [(3,1,2,4690732772209,PrimCert.small),(683,1,2,25013502967212,PrimCert.small),(3583,1,2,4282446151388,PrimCert.small)])),
  (39839,2005,(PrimCert.pock 1298514803 [(491,1,2,15267507433506,PrimCert.small),(911,1,2,12263138041813,PrimCert.small),(2903,1,2,5729409913227,PrimCert.small)]),(PrimCert.pock 292685227 [(179,1,2,7520912263088,PrimCert.small),(443,1,2,13733074889396,PrimCert.small),(3691,1,2,1297702192149,PrimCert.small)])),
  (40037,238,(PrimCert.pock 145307 [(145307,1,2,193443841,PrimCert.small)]),(PrimCert.pock 212803 [(241,1,2,48605530,PrimCert.small),(883,1,2,171885820,PrimCert.small)])),
  (40127,367,(PrimCert.pock 96451 [(96451,1,2,4197331469,PrimCert.small)]),(PrimCert.pock 108799 [(108799,1,2,1784337950,PrimCert.small)])),
  (40151,622,(PrimCert.pock 29980991 [(1459,1,2,7026255433,PrimCert.small),(20549,1,2,56344655167,PrimCert.small)]),(PrimCert.pock 23968057 [(419,1,2,55907328172,PrimCert.small),(57203,1,2,37767252366,PrimCert.small)])),
  (40427,151,(PrimCert.pock 1042537 [(271,1,2,167834958,PrimCert.small),(3847,1,2,174894960,PrimCert.small)]),(PrimCert.pock 27281 [(27281,1,2,298227971,PrimCert.small)])),
  (40529,160,(PrimCert.pock 139297 [(139297,1,2,48759058,PrimCert.small)]),(PrimCert.pock 198641 [(198641,1,2,40755545,PrimCert.small)])),
  (40637,1,(PrimCert.pock 103205281 [(10159,2,2,284141734,PrimCert.small)]),(PrimCert.pock 816659 [(457,1,2,1171682189,PrimCert.small),(1787,1,2,1344923589,PrimCert.small)])),
  (40697,238,(PrimCert.pock 254307046 [(2,1,5,127153523,PrimCert.small),(7,1,2,191542257,PrimCert.small),(17,1,2,199866844,PrimCert.small),(1068517,1,2,38146677,(PrimCert.pock 29681 [(67,1,2,80665,PrimCert.small),(443,1,2,925804,PrimCert.small)]))]),(PrimCert.pock 173707 [(173707,1,2,95139877,PrimCert.small)])),
  (40847,208,(PrimCert.pock 28087 [(28087,1,2,590072,PrimCert.small)]),(PrimCert.pock 108187 [(108187,1,2,4567853,PrimCert.small)])),
  (41141,226,(PrimCert.pock 11681 [(11681,1,2,18228457,PrimCert.small)]),(PrimCert.pock 106823 [(106823,1,2,95537654,PrimCert.small)])),
  (41177,385,(PrimCert.pock 238417 [(238417,1,2,9452037377,PrimCert.small)]),(PrimCert.pock 7207091 [(79,1,2,1730715432,PrimCert.small),(91229,1,2,5093974325,PrimCert.small)])),
  (41201,172,(PrimCert.pock 143569 [(143569,1,2,55661265,PrimCert.small)]),(PrimCert.pock 78371 [(109,1,2,124917649,PrimCert.small),(719,1,2,70587457,PrimCert.small)])),
  (41231,181,(PrimCert.pock 1793527 [(227,1,2,46595364,PrimCert.small),(7901,1,2,50835185,PrimCert.small)]),(PrimCert.pock 36343 [(36343,1,2,21113918,PrimCert.small)])),
  (41387,208,(PrimCert.pock 14207 [(14207,1,2,2241227,PrimCert.small)]),(PrimCert.pock 19359 [(3,4,3,2447053,PrimCert.small),(239,1,2,583550,PrimCert.small)])),
  (41411,202,(PrimCert.pock 7373 [(73,1,2,251188,PrimCert.small),(101,1,2,210141,PrimCert.small)]),(PrimCert.pock 991 [(991,1,2,23298,PrimCert.small)])),
  (41519,442,(PrimCert.pock 51677477 [(349,1,2,18132399203,PrimCert.small),(148073,1,2,1874192892,PrimCert.small)]),(PrimCert.pock 53306947 [(1019,1,2,1499202726,PrimCert.small),(52313,1,2,7171614150,PrimCert.small)])),
  (41609,2500,(PrimCert.pock 104325553 [(419,1,2,21022911790792,PrimCert.small),(248987,1,2,16611631992032,PrimCert.small)]),(PrimCert.pock 38544118811382 [(2,1,3,19272059405691,PrimCert.small),(3,1,2,19899150903672,PrimCert.small),(19,1,2,35970312620004,PrimCert.small),(36037,1,2,19971696429096,PrimCert.small),(9382199,1,2,38275228286264,(PrimCert.pock 39421 [(79,1,2,3138936,PrimCert.small),(499,1,2,9277063,PrimCert.small)]))])),
  (41759,2272,(PrimCert.pock 47557439 [(5437,1,2,5489182820204,PrimCert.small),(8747,1,2,17120996973974,PrimCert.small)]),(PrimCert.pock 7497318 [(2,1,2,13108352026449,PrimCert.small),(3,1,2,26171171528500,PrimCert.small),(127,1,2,13388708816879,PrimCert.small),(9839,1,2,7578597537294,PrimCert.small)])),
  (41849,205,PrimCert.small,PrimCert.small),
  (41957,4087,(PrimCert.pock 359676761 [(2741,1,2,26301429150277,PrimCert.small),(131221,1,2,198162820638160,PrimCert.small)]),(PrimCert.pock 182858099 [(11171,1,2,97244999454263,PrimCert.small),(16369,1,2,269763256945052,PrimCert.small)])),
  (41981,205,PrimCert.small,PrimCert.small),
  (42017,205,PrimCert.small,PrimCert.small),
  (42071,2332,(PrimCert.pock 3409656581 [(739,1,2,26072433346247,PrimCert.small),(2143,1,2,24874968878075,PrimCert.small),(2153,1,2,868917086216,PrimCert.small)]),(PrimCert.pock 30722229 [(3,2,2,12552819724853,PrimCert.small),(733,1,2,25803908447096,PrimCert.small),(4657,1,2,14223189797452,PrimCert.small)])),
  (42179,3067,(PrimCert.pock 10123562893 [(59879,1,2,48690908260110,PrimCert.small),(169067,1,2,61732924717190,PrimCert.small)]),(PrimCert.pock 15048288 [(2,5,7,43845150889584,PrimCert.small),(3,3,3,69229303804939,PrimCert.small),(17417,1,2,54278956234628,PrimCert.small)])),
  (42221,190,(PrimCert.pock 8693 [(8693,1,2,20291704,PrimCert.small)]),(PrimCert.pock 60043 [(97,1,2,30749715,PrimCert.small),(619,1,2,21431193,PrimCert.small)])),
  (42281,433,(PrimCert.pock 498991 [(229,1,2,656821108,PrimCert.small),(2179,1,2,779253823,PrimCert.small)]),(PrimCert.pock 675683 [(821,1,2,10862492217,PrimCert.small),(823,1,2,15391917722,PrimCert.small)])),
  (42407,1015,(PrimCert.pock 13303853 [(1259,1,2,7593320594,PrimCert.small),(10567,1,2,560863593099,PrimCert.small)]),(PrimCert.pock 195940643 [(5279,1,2,126609667881,PrimCert.small),(37117,1,2,457690110626,PrimCert.small)])),
  (42461,613,(PrimCert.pock 111094223476 [(2,2,2,55547111738,PrimCert.small),(32719,1,2,88732668623,PrimCert.small),(848851,1,2,89398107464,(PrimCert.pock 5659 [(5659,1,2,181445,PrimCert.small)]))]),(PrimCert.pock 29720231 [(4889,1,2,27557454959,PrimCert.small),(6079,1,2,513371006,PrimCert.small)])),
  (42569,25,(PrimCert.pock 175229 [(175229,1,2,885167995,PrimCert.small)]),(PrimCert.pock 401117 [(37,2,2,345653085,PrimCert.small),(293,1,2,733374991,PrimCert.small)])),
  (42641,160,(PrimCert.pock 129641 [(129641,1,2,121067630,PrimCert.small)]),(PrimCert.pock 18257 [(18257,1,2,127462848,PrimCert.small)])),
  (42701,1519,(PrimCert.pock 78595717 [(2003,1,2,4144037056765,PrimCert.small),(39239,1,2,4964606513106,PrimCert.small)]),(PrimCert.pock 14596667 [(1489,1,2,389218730598,PrimCert.small),(9803,1,2,2107168569144,PrimCert.small)])),
  (42839,415,(PrimCert.pock 432689 [(127,1,2,11342913960,PrimCert.small),(3407,1,2,8905412563,PrimCert.small)]),(PrimCert.pock 232549 [(232549,1,2,12943739857,PrimCert.small)])),
  (42899,175,(PrimCert.pock 394375 [(5,4,2,70344421,PrimCert.small),(631,1,2,134660504,PrimCert.small)]),(PrimCert.pock 154991 [(154991,1,2,1293862,PrimCert.small)])),
  (43049,2545,(PrimCert.pock 492341189 [(7639,1,2,18969770352158,PrimCert.small),(64451,1,2,36332347488057,PrimCert.small)]),(PrimCert.pock 24556049 [(7,1,2,37787516191002,PrimCert.small),(37,1,2,25974671992732,PrimCert.small),(94811,1,2,16866523605971,PrimCert.small)])),
  (43319,157,(PrimCert.pock 90023 [(90023,1,2,251710828,PrimCert.small)]),(PrimCert.pock 44449 [(44449,1,2,206120267,PrimCert.small)])),
  (43397,163,(PrimCert.pock 1939601 [(43,2,2,40597856,PrimCert.small),(1049,1,2,43802831,PrimCert.small)]),(PrimCert.pock 97919 [(97919,1,2,20234313,PrimCert.small)])),
  (43541,244,(PrimCert.pock 20773 [(20773,1,2,100255495,PrimCert.small)]),(PrimCert.pock 181447 [(7,3,2,236346733,PrimCert.small),(23,2,2,131935784,PrimCert.small)])),
  (43577,58,(PrimCert.pock 103091 [(103091,1,2,482901853,PrimCert.small)]),(PrimCert.pock 469537 [(617,1,2,1030225044,PrimCert.small),(761,1,2,1572917764,PrimCert.small)])),
  (43607,211,(PrimCert.pock 14407 [(14407,1,2,85795,PrimCert.small)]),(PrimCert.pock 941 [(941,1,2,522358,PrimCert.small)])),
  (43649,142,(PrimCert.pock 216973 [(216973,1,2,285843200,PrimCert.small)]),(PrimCert.pock 28619 [(28619,1,2,282069872,PrimCert.small)]))
]

def chunk11 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (43781,226,(PrimCert.pock 212869 [(212869,1,2,19473674,PrimCert.small)]),(PrimCert.pock 77803 [(11,2,2,20725308,PrimCert.small),(643,1,2,50245462,PrimCert.small)])),
  (43787,241,(PrimCert.pock 57587 [(57587,1,2,152695290,PrimCert.small)]),(PrimCert.pock 466481 [(193,1,2,154467038,PrimCert.small),(2417,1,2,74200793,PrimCert.small)])),
  (43889,142,(PrimCert.pock 562875766 [(2,1,5,281437883,PrimCert.small),(647,1,2,261598605,PrimCert.small),(434989,1,2,308141902,(PrimCert.pock 12083 [(43,1,2,25818,PrimCert.small),(281,1,2,245119,PrimCert.small)]))]),(PrimCert.pock 85909 [(85909,1,2,375081151,PrimCert.small)])),
  (43961,316,(PrimCert.pock 314311 [(257,1,2,2496269676,PrimCert.small),(1223,1,2,1309182646,PrimCert.small)]),(PrimCert.pock 77521 [(77521,1,2,1647237244,PrimCert.small)])),
  (44027,310,(PrimCert.pock 214763 [(214763,1,2,209695499,PrimCert.small)]),(PrimCert.pock 22596647 [(439,1,2,669600921,PrimCert.small),(51473,1,2,714998545,PrimCert.small)])),
  (44087,220,(PrimCert.pock 422777 [(619,1,2,4972033,PrimCert.small),(683,1,2,6836117,PrimCert.small)]),(PrimCert.pock 68897 [(68897,1,2,4249439,PrimCert.small)])),
  (44129,265,(PrimCert.pock 740219 [(109,1,2,482479705,PrimCert.small),(6791,1,2,162577493,PrimCert.small)]),(PrimCert.pock 274819 [(199,1,2,378177515,PrimCert.small),(1381,1,2,347027630,PrimCert.small)])),
  (44201,241,(PrimCert.pock 2408183 [(1321,1,2,27225808,PrimCert.small),(1823,1,2,19927563,PrimCert.small)]),(PrimCert.pock 99409 [(99409,1,2,177830946,PrimCert.small)])),
  (44267,208,(PrimCert.pock 125777 [(125777,1,2,619514,PrimCert.small)]),(PrimCert.pock 55901 [(55901,1,2,622790,PrimCert.small)])),
  (44279,2632,(PrimCert.pock 32054248 [(2,3,3,23688842546828,PrimCert.small),(17,1,5,11553767937063,PrimCert.small),(31,1,2,6909372950504,PrimCert.small),(7603,1,2,31261828719656,PrimCert.small)]),(PrimCert.pock 13522422 [(2,1,2,23688842546829,PrimCert.small),(3,1,19,27122032650160,PrimCert.small),(571,1,2,19200648080371,PrimCert.small),(3947,1,2,3655184957097,PrimCert.small)])),
  (44381,316,(PrimCert.pock 68909 [(68909,1,2,2430898294,PrimCert.small)]),(PrimCert.pock 85159 [(85159,1,2,218653580,PrimCert.small)])),
  (44531,211,PrimCert.small,PrimCert.small),
  (44621,208,(PrimCert.pock 10009 [(10009,1,2,552052,PrimCert.small)]),(PrimCert.pock 3373 [(3373,1,2,1833099,PrimCert.small)])),
  (44699,307,(PrimCert.pock 2617487 [(1061,1,2,1838563901,PrimCert.small),(2467,1,2,992169686,PrimCert.small)]),(PrimCert.pock 2455202808 [(2,3,7,1227601404,PrimCert.small),(3,2,2,2289988903,PrimCert.small),(34100039,1,2,1842219103,(PrimCert.pock 13457 [(13457,1,2,2825255,PrimCert.small)]))])),
  (44771,193,(PrimCert.pock 14145169 [(2833,1,2,29362428,PrimCert.small),(4993,1,2,23904559,PrimCert.small)]),(PrimCert.pock 40823 [(40823,1,2,53853789,PrimCert.small)])),
  (45119,835,(PrimCert.pock 96866113 [(1979,1,2,106727347713,PrimCert.small),(48947,1,2,62161188376,PrimCert.small)]),(PrimCert.pock 1594776 [(2,3,5,212621118036,PrimCert.small),(3,1,2,241602123274,PrimCert.small),(66449,1,2,2236393801,PrimCert.small)])),
  (45137,238,(PrimCert.pock 9457949 [(1051,1,2,43224310,PrimCert.small),(8999,1,2,115226579,PrimCert.small)]),(PrimCert.pock 35141 [(35141,1,2,87860938,PrimCert.small)])),
  (45179,430,(PrimCert.pock 6277157 [(1709,1,2,11308675978,PrimCert.small),(3673,1,2,17181125141,PrimCert.small)]),(PrimCert.pock 2675707 [(1069,1,2,10043214354,PrimCert.small),(2503,1,2,4147047312,PrimCert.small)])),
  (45317,271,(PrimCert.pock 156131 [(156131,1,2,767774929,PrimCert.small)]),(PrimCert.pock 32059 [(32059,1,2,180843428,PrimCert.small)])),
  (45341,214,PrimCert.small,PrimCert.small),
  (45587,145,(PrimCert.pock 682457 [(29,1,2,145262120,PrimCert.small),(101,1,2,159961415,PrimCert.small),(233,1,2,209789618,PrimCert.small)]),(PrimCert.pock 151201 [(151201,1,2,166775606,PrimCert.small)])),
  (45821,208,(PrimCert.pock 28183 [(28183,1,2,33752,PrimCert.small)]),(PrimCert.pock 35153 [(35153,1,2,5737658,PrimCert.small)])),
  (46049,2170,(PrimCert.pock 21742179450370 [(2,1,2,10871089725185,PrimCert.small),(5,1,2,18645508147862,PrimCert.small),(19,1,2,4462080166487,PrimCert.small),(163,1,2,5817659036124,PrimCert.small),(702040021,1,2,703061931232,(PrimCert.pock 1063697 [(439,1,2,84246573,PrimCert.small),(2423,1,2,609033931,PrimCert.small)]))]),(PrimCert.pock 4705191 [(3,2,2,15701995583361,PrimCert.small),(59,1,2,1204595567760,PrimCert.small),(8861,1,2,572747790188,PrimCert.small)])),
  (46091,604,(PrimCert.pock 357695867 [(4513,1,2,56443578827,PrimCert.small),(79259,1,2,37396848915,PrimCert.small)]),(PrimCert.pock 27985021 [(283,1,2,84274504922,PrimCert.small),(98887,1,2,94569157940,PrimCert.small)])),
  (46181,64,(PrimCert.pock 110863 [(110863,1,2,1577363676,PrimCert.small)]),(PrimCert.pock 5367113 [(1151,1,2,29842462,PrimCert.small),(4663,1,2,899963792,PrimCert.small)])),
  (46271,73,(PrimCert.pock 1243507 [(857,1,2,1522391347,PrimCert.small),(1451,1,2,472489073,PrimCert.small)]),(PrimCert.pock 114077 [(114077,1,2,1054807586,PrimCert.small)])),
  (46307,136,(PrimCert.pock 167269 [(167269,1,2,462744440,PrimCert.small)]),(PrimCert.pock 940939 [(359,1,2,277521776,PrimCert.small),(2621,1,2,500668191,PrimCert.small)])),
  (46349,217,(PrimCert.pock 68477 [(68477,1,2,433957,PrimCert.small)]),(PrimCert.pock 91303 [(91303,1,2,434777,PrimCert.small)])),
  (46439,1255,(PrimCert.pock 1626025 [(5,2,2,2241440908600,PrimCert.small),(193,1,2,1936001168901,PrimCert.small),(337,1,2,2188588109891,PrimCert.small)]),(PrimCert.pock 2336575160652 [(2,2,2,1168287580326,PrimCert.small),(3,1,3,90961908555,PrimCert.small),(194714596721,1,2,423950023044,(PrimCert.pock 51785797 [(7,3,3,55543410773,PrimCert.small),(150979,1,2,97361145949,PrimCert.small)]))])),
  (46589,190,(PrimCert.pock 18679 [(18679,1,2,107702961,PrimCert.small)]),(PrimCert.pock 58771 [(58771,1,2,69431488,PrimCert.small)])),
  (46679,37,(PrimCert.pock 2052996136 [(2,3,3,1026498068,PrimCert.small),(256624517,1,2,297885714,(PrimCert.pock 28151 [(28151,1,2,41652341,PrimCert.small)]))]),(PrimCert.pock 159073 [(159073,1,2,1411512648,PrimCert.small)])),
  (46769,922,(PrimCert.pock 1190618063 [(19759,1,2,436524706133,PrimCert.small),(60257,1,2,127746204183,PrimCert.small)]),(PrimCert.pock 645314990148 [(2,2,2,322657495074,PrimCert.small),(3,2,2,462434671093,PrimCert.small),(1069,1,2,379918868919,PrimCert.small),(16768397,1,2,562600572282,(PrimCert.pock 135229 [(271,1,2,14384466,PrimCert.small),(499,1,2,1199670,PrimCert.small)]))])),
  (46817,217,PrimCert.small,PrimCert.small),
  (46829,280,(PrimCert.pock 55621 [(55621,1,2,398227962,PrimCert.small)]),(PrimCert.pock 70123 [(70123,1,2,75566484,PrimCert.small)])),
  (47057,376,(PrimCert.pock 48348229 [(4817,1,2,844761222,PrimCert.small),(10037,1,2,5665878338,PrimCert.small)]),(PrimCert.pock 1722043 [(751,1,2,1962067852,PrimCert.small),(2293,1,2,2936706018,PrimCert.small)])),
  (47147,217,PrimCert.small,PrimCert.small),
  (47351,847,(PrimCert.pock 14203661 [(353,1,2,189267929335,PrimCert.small),(40237,1,2,413047482117,PrimCert.small)]),(PrimCert.pock 813588 [(2,2,2,224488862106,PrimCert.small),(3,1,2,125573088586,PrimCert.small),(151,1,2,394790691456,PrimCert.small),(449,1,2,213590370163,PrimCert.small)])),
  (47387,253,(PrimCert.pock 678848 [(2,6,3,138145568,PrimCert.small),(10607,1,2,112801147,PrimCert.small)]),(PrimCert.pock 40787 [(40787,1,2,11665789,PrimCert.small)])),
  (47417,265,(PrimCert.pock 90439 [(90439,1,2,217087016,PrimCert.small)]),(PrimCert.pock 140977 [(140977,1,2,428832450,PrimCert.small)])),
  (47657,175,(PrimCert.pock 193651 [(197,1,2,72690356,PrimCert.small),(983,1,2,240838875,PrimCert.small)]),(PrimCert.pock 241741 [(103,1,2,256852392,PrimCert.small),(2347,1,2,58468250,PrimCert.small)])),
  (47699,10,(PrimCert.pock 2265664810 [(2,1,2,1132832405,PrimCert.small),(5,1,2,1372008905,PrimCert.small),(226566481,1,2,380932891,(PrimCert.pock 134861 [(17,1,2,189555691,PrimCert.small),(7933,1,2,84373393,PrimCert.small)]))]),(PrimCert.pock 2659231 [(89,1,2,2214474679,PrimCert.small),(29879,1,2,1396390262,PrimCert.small)])),
  (47711,226,(PrimCert.pock 4273 [(4273,1,2,10758994,PrimCert.small)]),(PrimCert.pock 5861 [(5861,1,2,5451115,PrimCert.small)]))
]

def chunk12 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (47741,34,(PrimCert.pock 2666047 [(439,1,2,667584445,PrimCert.small),(6073,1,2,2132358387,PrimCert.small)]),(PrimCert.pock 574117 [(383,1,2,1474697888,PrimCert.small),(1499,1,2,1639493323,PrimCert.small)])),
  (47777,1057,(PrimCert.pock 2645920 [(2,5,3,571885179920,PrimCert.small),(5,1,2,1053141160964,PrimCert.small),(23,1,2,1000072759837,PrimCert.small),(719,1,2,863678119535,PrimCert.small)]),(PrimCert.pock 12212723 [(683,1,2,550646178402,PrimCert.small),(17881,1,2,749800377211,PrimCert.small)])),
  (47807,190,(PrimCert.pock 18269 [(18269,1,2,68851853,PrimCert.small)]),(PrimCert.pock 1142117 [(727,1,2,81490539,PrimCert.small),(1571,1,2,124721832,PrimCert.small)])),
  (48119,100,(PrimCert.pock 229189 [(229189,1,2,586303623,PrimCert.small)]),(PrimCert.pock 1453058262 [(2,1,3,726529131,PrimCert.small),(3,2,2,468425239,PrimCert.small),(80725459,1,2,237157192,(PrimCert.pock 1223113 [(359,1,2,66099524,PrimCert.small),(3407,1,2,3217917,PrimCert.small)]))])),
  (48311,412,(PrimCert.pock 915899 [(41,1,2,5838081574,PrimCert.small),(89,1,2,2704082189,PrimCert.small),(251,1,2,8680218840,PrimCert.small)]),(PrimCert.pock 1630831 [(1193,1,2,3972010460,PrimCert.small),(1367,1,2,13539039614,PrimCert.small)])),
  (48407,220,PrimCert.small,PrimCert.small),
  (48479,22,(PrimCert.pock 73609 [(73609,1,2,840888214,PrimCert.small)]),(PrimCert.pock 2303520048 [(2,4,7,1151760024,PrimCert.small),(3,2,2,1982383008,PrimCert.small),(15996667,1,2,1601714898,(PrimCert.pock 380873 [(127,1,2,7282046,PrimCert.small),(2999,1,2,77929,PrimCert.small)]))])),
  (48539,220,PrimCert.small,PrimCert.small),
  (48647,3802,(PrimCert.pock 96977575 [(5,2,3,98778953919264,PrimCert.small),(311,1,2,127124923685534,PrimCert.small),(12473,1,2,107765265057633,PrimCert.small)]),(PrimCert.pock 45475973 [(29,1,2,24171060998632,PrimCert.small),(701,1,2,116493062077761,PrimCert.small),(2237,1,2,50841011234413,PrimCert.small)])),
  (48677,2788,(PrimCert.pock 25782572 [(2,2,2,29832150345038,PrimCert.small),(197,1,2,59173148342568,PrimCert.small),(32719,1,2,7873058215288,PrimCert.small)]),(PrimCert.pock 5705134891 [(22877,1,2,22946102874821,PrimCert.small),(249383,1,2,37386506896965,PrimCert.small)])),
  (48731,175,(PrimCert.pock 22877 [(22877,1,2,119603813,PrimCert.small)]),(PrimCert.pock 30661 [(30661,1,2,259158949,PrimCert.small)])),
  (48779,142,(PrimCert.pock 54421 [(54421,1,2,291160229,PrimCert.small)]),(PrimCert.pock 4264679 [(167,1,2,727397251,PrimCert.small),(25537,1,2,12544963,PrimCert.small)])),
  (48821,265,(PrimCert.pock 458131480 [(2,3,3,229065740,PrimCert.small),(5,1,2,441695998,PrimCert.small),(23,1,2,138850143,PrimCert.small),(497969,1,2,325465590,(PrimCert.pock 31123 [(31123,1,2,8214,PrimCert.small)]))]),(PrimCert.pock 42349 [(42349,1,2,146877289,PrimCert.small)])),
  (48857,202,(PrimCert.pock 175273 [(7,4,2,1529208,PrimCert.small),(73,1,2,53301762,PrimCert.small)]),(PrimCert.pock 43937 [(53,1,2,24483445,PrimCert.small),(829,1,2,44597141,PrimCert.small)])),
  (48869,217,(PrimCert.pock 36007 [(36007,1,2,2589454,PrimCert.small)]),(PrimCert.pock 22961 [(22961,1,2,1079183,PrimCert.small)])),
  (48989,220,(PrimCert.pock 1021 [(1021,1,2,24580,PrimCert.small)]),(PrimCert.pock 1231 [(1231,1,2,71431,PrimCert.small)])),
  (49031,238,(PrimCert.pock 15439 [(15439,1,2,51799727,PrimCert.small)]),(PrimCert.pock 83273 [(83273,1,2,44868339,PrimCert.small)])),
  (49121,226,(PrimCert.pock 15289 [(15289,1,2,1663782,PrimCert.small)]),(PrimCert.pock 45503 [(45503,1,2,3590789,PrimCert.small)])),
  (49169,232,(PrimCert.pock 8233 [(8233,1,2,15022386,PrimCert.small)]),(PrimCert.pock 277811 [(353,1,2,325791,PrimCert.small),(787,1,2,6291448,PrimCert.small)])),
  (49199,82,(PrimCert.pock 1804125706 [(2,1,2,902062853,PrimCert.small),(41,1,2,1709183567,PrimCert.small),(22001533,1,2,1258272633,(PrimCert.pock 7079 [(7079,1,2,12971,PrimCert.small)]))]),(PrimCert.pock 92977 [(109,1,2,1545807206,PrimCert.small),(853,1,2,337941485,PrimCert.small)])),
  (49277,2521,(PrimCert.pock 5305190021 [(1571,1,2,11977517649286,PrimCert.small),(1747,1,2,26812856407973,PrimCert.small),(1933,1,2,15520634596307,PrimCert.small)]),(PrimCert.pock 17592017 [(97,1,2,13284137988769,PrimCert.small),(181361,1,2,36799363843898,PrimCert.small)])),
  (49331,208,(PrimCert.pock 7759 [(7759,1,2,34641890,PrimCert.small)]),(PrimCert.pock 59561 [(59561,1,2,16660907,PrimCert.small)])),
  (49367,187,(PrimCert.pock 1884569 [(17,2,2,71797484,PrimCert.small),(6521,1,2,44274335,PrimCert.small)]),(PrimCert.pock 154243 [(154243,1,2,120379384,PrimCert.small)])),
  (49391,406,(PrimCert.pock 190393549 [(2089,1,2,7067819971,PrimCert.small),(91141,1,2,8228587726,PrimCert.small)]),(PrimCert.pock 25241569 [(557,1,2,12165647710,PrimCert.small),(45317,1,2,724004092,PrimCert.small)])),
  (49409,97,(PrimCert.pock 101833 [(101833,1,2,913049754,PrimCert.small)]),(PrimCert.pock 80491 [(80491,1,2,1248116868,PrimCert.small)])),
  (49529,382,(PrimCert.pock 1630747 [(73,1,2,9103395759,PrimCert.small),(89,1,2,261880514,PrimCert.small),(251,1,2,3933551171,PrimCert.small)]),(PrimCert.pock 152849 [(353,1,2,7872875703,PrimCert.small),(433,1,2,9095651564,PrimCert.small)])),
  (49547,223,PrimCert.small,PrimCert.small),
  (49667,220,(PrimCert.pock 6803 [(6803,1,2,391160,PrimCert.small)]),(PrimCert.pock 17839 [(17839,1,2,781655,PrimCert.small)])),
  (49739,805,(PrimCert.pock 357946138600 [(2,3,3,178973069300,PrimCert.small),(5,2,2,352635651808,PrimCert.small),(971,1,2,351710438795,PrimCert.small),(1843183,1,2,50377968923,(PrimCert.pock 3103 [(29,1,2,1758206,PrimCert.small),(107,1,2,878385,PrimCert.small)]))]),(PrimCert.pock 357946138602 [(2,1,2,178973069301,PrimCert.small),(3,2,2,5265753059,PrimCert.small),(13,1,2,158203394230,PrimCert.small),(1529684353,1,2,123779583247,(PrimCert.pock 385408 [(2,7,5,764842176,PrimCert.small),(3011,1,2,467995372,PrimCert.small)]))])),
  (49787,220,(PrimCert.pock 43727 [(73,1,3,296692,PrimCert.small),(599,1,2,216453,PrimCert.small)]),(PrimCert.pock 64133 [(59,1,2,1809289,PrimCert.small),(1087,1,2,1511479,PrimCert.small)])),
  (49919,1312,(PrimCert.pock 6082208 [(2,5,3,1396830765968,PrimCert.small),(11,1,2,2108920193745,PrimCert.small),(37,1,2,1747807646147,PrimCert.small),(467,1,2,1708866385955,PrimCert.small)]),(PrimCert.pock 2483226 [(2,1,2,1396830765969,PrimCert.small),(3,2,3,1649120749650,PrimCert.small),(137957,1,2,622229453227,PrimCert.small)])),
  (49937,793,(PrimCert.pock 901976 [(2,3,3,167569552268,PrimCert.small),(31,1,2,124552809868,PrimCert.small),(3637,1,2,233939792169,PrimCert.small)]),(PrimCert.pock 5351779 [(163,1,2,119667818587,PrimCert.small),(32833,1,2,268361598805,PrimCert.small)])),
  (49991,1534,(PrimCert.pock 6389923 [(1307,1,2,4261837720666,PrimCert.small),(4889,1,2,1585196950162,PrimCert.small)]),(PrimCert.pock 1339537631 [(32831,1,2,3057446429758,PrimCert.small),(40801,1,2,2079229519664,PrimCert.small)])),
  (50021,3112,(PrimCert.pock 26227072 [(2,7,3,46412016720320,PrimCert.small),(61,1,2,23066693739245,PrimCert.small),(3359,1,2,70027531996563,PrimCert.small)]),(PrimCert.pock 1112277823 [(27953,1,2,81184449348693,PrimCert.small),(39791,1,2,35107875393923,PrimCert.small)])),
  (50051,226,(PrimCert.pock 21017 [(21017,1,2,154985,PrimCert.small)]),(PrimCert.pock 7961 [(19,1,2,781776,PrimCert.small),(419,1,2,667,PrimCert.small)])),
  (50129,190,(PrimCert.pock 196813030 [(2,1,7,98406515,PrimCert.small),(5,1,2,106330664,PrimCert.small),(19681303,1,2,121396894,(PrimCert.pock 172643 [(172643,1,2,3851451,PrimCert.small)]))]),(PrimCert.pock 630811 [(353,1,2,103804102,PrimCert.small),(1787,1,2,1319691,PrimCert.small)])),
  (50261,232,(PrimCert.pock 72544 [(2,5,3,6347600,PrimCert.small),(2267,1,2,408615,PrimCert.small)]),(PrimCert.pock 54253 [(227,1,2,9608824,PrimCert.small),(239,1,2,7201478,PrimCert.small)])),
  (50459,1102,(PrimCert.pock 13911893 [(401,1,2,1266982730650,PrimCert.small),(34693,1,2,975123954905,PrimCert.small)]),(PrimCert.pock 1354767964128 [(2,5,7,677383982064,PrimCert.small),(3,3,2,1032606483870,PrimCert.small),(17,1,2,885488794922,PrimCert.small),(92236381,1,2,1215492827768,(PrimCert.pock 1537273 [(311,1,2,28006373,PrimCert.small),(4943,1,2,10682646,PrimCert.small)]))])),
  (50549,3865,(PrimCert.pock 89986073 [(769,1,2,72385937378862,PrimCert.small),(117017,1,2,160306927647518,PrimCert.small)]),(PrimCert.pock 36353817 [(3,2,3,66847989244152,PrimCert.small),(521,1,2,87218552625867,PrimCert.small),(7753,1,2,66586319445839,PrimCert.small)])),
  (50591,187,(PrimCert.pock 244047070 [(2,1,7,122023535,PrimCert.small),(5,1,2,188678756,PrimCert.small),(17,1,2,156649064,PrimCert.small),(1435571,1,2,50716817,(PrimCert.pock 1613 [(1613,1,2,764935,PrimCert.small)]))]),(PrimCert.pock 2542157 [(883,1,2,219317453,PrimCert.small),(2879,1,2,58628384,PrimCert.small)])),
  (50891,223,(PrimCert.pock 51941 [(51941,1,2,928577,PrimCert.small)]),(PrimCert.pock 5359 [(23,1,2,1009811,PrimCert.small),(233,1,2,1199727,PrimCert.small)])),
  (50969,1900,(PrimCert.pock 244814489 [(14731,1,2,6267966251057,PrimCert.small),(16619,1,2,9749859549537,PrimCert.small)]),(PrimCert.pock 19368045353 [(92467,1,2,4278509737427,PrimCert.small),(209459,1,2,1780419902599,PrimCert.small)])),
  (51059,262,(PrimCert.pock 309232486 [(2,1,5,154616243,PrimCert.small),(19,1,2,262104555,PrimCert.small),(8137697,1,2,173346578,(PrimCert.pock 68384 [(2,5,3,4068848,PrimCert.small),(2137,1,2,7252018,PrimCert.small)]))]),(PrimCert.pock 12884687 [(937,1,2,297699689,PrimCert.small),(13751,1,2,294522814,PrimCert.small)])),
  (51131,226,PrimCert.small,PrimCert.small),
  (51197,226,PrimCert.small,PrimCert.small),
  (51239,130,(PrimCert.pock 23583341 [(4057,1,2,845252606,PrimCert.small),(5813,1,2,760077745,PrimCert.small)]),(PrimCert.pock 342383 [(89,1,2,1119603587,PrimCert.small),(3847,1,2,166353639,PrimCert.small)])),
  (51341,4153,(PrimCert.pock 147836411 [(11093,1,2,39575565529362,PrimCert.small),(13327,1,2,290473305260093,PrimCert.small)]),(PrimCert.pock 38362033 [(1021,1,2,236882900953882,PrimCert.small),(37573,1,2,84778481306316,PrimCert.small)])),
  (51347,133,(PrimCert.pock 8329861 [(607,1,2,813436181,PrimCert.small),(13723,1,2,226085731,PrimCert.small)]),(PrimCert.pock 249419 [(249419,1,2,206764201,PrimCert.small)])),
  (51419,100,(PrimCert.pock 55663 [(55663,1,2,301914818,PrimCert.small)]),(PrimCert.pock 1821161 [(281,1,2,1336202401,PrimCert.small),(6481,1,2,1148086917,PrimCert.small)])),
  (51437,43,(PrimCert.pock 435833 [(59,1,2,1371393811,PrimCert.small),(83,1,2,473892626,PrimCert.small),(89,1,2,2272230934,PrimCert.small)]),(PrimCert.pock 192047 [(192047,1,2,2419823746,PrimCert.small)])),
  (51479,3472,(PrimCert.pock 33998944 [(2,5,3,72039665463248,PrimCert.small),(7,2,2,101670747007443,PrimCert.small),(21683,1,2,49469903546492,PrimCert.small)]),(PrimCert.pock 15232109 [(3221,1,2,128894963012098,PrimCert.small),(4729,1,2,81031899802716,PrimCert.small)]))
]

def chunk13 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (51719,367,(PrimCert.pock 139709 [(139709,1,2,1965291551,PrimCert.small)]),(PrimCert.pock 191222813 [(11909,1,2,2154469799,PrimCert.small),(16057,1,2,4533067896,PrimCert.small)])),
  (51767,2467,(PrimCert.pock 47732899 [(419,1,2,3098082270981,PrimCert.small),(113921,1,2,951316925125,PrimCert.small)]),(PrimCert.pock 16550984 [(2,3,5,18206521001076,PrimCert.small),(23,1,2,10669890230415,PrimCert.small),(293,1,2,23572317402403,PrimCert.small),(307,1,2,21038254677858,PrimCert.small)])),
  (51827,226,(PrimCert.pock 21701 [(21701,1,2,91912,PrimCert.small)]),(PrimCert.pock 2239 [(2239,1,2,9233,PrimCert.small)])),
  (51869,235,(PrimCert.pock 10333 [(10333,1,2,3863030,PrimCert.small)]),(PrimCert.pock 7057 [(7057,1,2,763394,PrimCert.small)])),
  (51971,262,(PrimCert.pock 1463101 [(257,1,2,216305925,PrimCert.small),(5693,1,2,59601966,PrimCert.small)]),(PrimCert.pock 98999 [(98999,1,2,73128639,PrimCert.small)])),
  (52067,127,(PrimCert.pock 79187 [(79187,1,2,1114065612,PrimCert.small)]),(PrimCert.pock 96011 [(67,1,2,482565784,PrimCert.small),(1433,1,2,888737128,PrimCert.small)])),
  (52181,178,(PrimCert.pock 420127186 [(2,1,2,210063593,PrimCert.small),(353,1,2,126548955,PrimCert.small),(595081,1,2,317571682,(PrimCert.pock 783 [(3,3,2,506733,PrimCert.small),(29,1,2,558244,PrimCert.small)]))]),(PrimCert.pock 158419 [(158419,1,2,228799517,PrimCert.small)])),
  (52289,280,(PrimCert.pock 486989 [(19,3,2,419304226,PrimCert.small),(71,1,2,493575604,PrimCert.small)]),(PrimCert.pock 681784602 [(2,1,2,340892301,PrimCert.small),(3,1,2,214620352,PrimCert.small),(113630767,1,2,248905490,(PrimCert.pock 167597 [(167597,1,2,52698236,PrimCert.small)]))])),
  (52361,232,(PrimCert.pock 3475 [(5,2,3,1822347,PrimCert.small),(139,1,2,1624198,PrimCert.small)]),(PrimCert.pock 1811 [(1811,1,2,102280,PrimCert.small)])),
  (52541,154,(PrimCert.pock 4565279 [(167,1,2,223260881,PrimCert.small),(27337,1,2,539782088,PrimCert.small)]),(PrimCert.pock 47917 [(47917,1,2,206591497,PrimCert.small)])),
  (52709,172,(PrimCert.pock 133691449 [(6271,1,2,462525869,PrimCert.small),(21319,1,2,351149428,PrimCert.small)]),(PrimCert.pock 4244173 [(547,1,2,394769623,PrimCert.small),(7759,1,2,134184968,PrimCert.small)])),
  (52859,1177,(PrimCert.pock 2383532 [(2,2,2,887738151038,PrimCert.small),(107,1,2,431242724787,PrimCert.small),(5569,1,2,732862973590,PrimCert.small)]),(PrimCert.pock 66842719 [(373,1,2,576726688198,PrimCert.small),(179203,1,2,1350961987001,PrimCert.small)])),
  (52901,46,(PrimCert.pock 135103 [(167,1,2,1231014894,PrimCert.small),(809,1,2,1932823157,PrimCert.small)]),(PrimCert.pock 74731 [(74731,1,2,1789050502,PrimCert.small)])),
  (53087,175,(PrimCert.pock 44111 [(44111,1,2,311621683,PrimCert.small)]),(PrimCert.pock 254819 [(37,1,3,18711862,PrimCert.small),(71,1,2,375481643,PrimCert.small),(97,1,2,2982372,PrimCert.small)])),
  (53147,178,(PrimCert.pock 2038321 [(1259,1,2,210180870,PrimCert.small),(1619,1,2,358390391,PrimCert.small)]),(PrimCert.pock 892753 [(19,2,2,68420052,PrimCert.small),(2473,1,2,387744702,PrimCert.small)])),
  (53171,49,(PrimCert.pock 176017 [(176017,1,2,2565683361,PrimCert.small)]),(PrimCert.pock 17183953 [(1297,1,2,1073728345,PrimCert.small),(13249,1,2,1625677156,PrimCert.small)])),
  (53231,229,(PrimCert.pock 78041 [(78041,1,2,259525,PrimCert.small)]),(PrimCert.pock 991 [(991,1,2,568530,PrimCert.small)])),
  (53267,436,(PrimCert.pock 46342019 [(37,2,2,3282015051,PrimCert.small),(33851,1,2,18566665443,PrimCert.small)]),(PrimCert.pock 346706957 [(3037,1,2,13489585882,PrimCert.small),(114161,1,2,11984362475,PrimCert.small)])),
  (53279,2497,(PrimCert.pock 11261836 [(2,2,2,19106892897698,PrimCert.small),(1663,1,2,37041424879647,PrimCert.small),(1693,1,2,18292969333970,PrimCert.small)]),(PrimCert.pock 11844678 [(2,1,3,19106892897699,PrimCert.small),(3,1,3,22854493898958,PrimCert.small),(23,1,2,17952000875999,PrimCert.small),(85831,1,2,6399815882068,PrimCert.small)])),
  (53549,160,(PrimCert.pock 476309 [(331,1,2,416360624,PrimCert.small),(1439,1,2,181840369,PrimCert.small)]),(PrimCert.pock 11835557 [(521,1,2,371911708,PrimCert.small),(22717,1,2,427178300,PrimCert.small)])),
  (53591,196,(PrimCert.pock 149533 [(149533,1,2,69525751,PrimCert.small)]),(PrimCert.pock 441151 [(37,1,2,99329742,PrimCert.small),(11923,1,2,109740220,PrimCert.small)])),
  (53609,262,(PrimCert.pock 16421 [(16421,1,2,57843450,PrimCert.small)]),(PrimCert.pock 60377 [(173,1,2,157363571,PrimCert.small),(349,1,2,88866068,PrimCert.small)])),
  (53717,76,(PrimCert.pock 5271421 [(1447,1,2,1740681900,PrimCert.small),(3643,1,2,1305109148,PrimCert.small)]),(PrimCert.pock 64067 [(64067,1,2,786289824,PrimCert.small)])),
  (53897,223,(PrimCert.pock 95453 [(53,1,2,7452982,PrimCert.small),(1801,1,2,8752527,PrimCert.small)]),(PrimCert.pock 20107 [(20107,1,2,2772213,PrimCert.small)])),
  (54011,139,(PrimCert.pock 110953 [(181,1,2,850074020,PrimCert.small),(613,1,2,1171723809,PrimCert.small)]),(PrimCert.pock 68687 [(68687,1,2,844844882,PrimCert.small)])),
  (54401,1126,(PrimCert.pock 5226341 [(1069,1,2,1289282352054,PrimCert.small),(4889,1,2,1405163122149,PrimCert.small)]),(PrimCert.pock 33748661 [(163,1,2,621477333038,PrimCert.small),(197,1,2,951500743653,PrimCert.small),(1051,1,2,37542513625,PrimCert.small)])),
  (54419,232,(PrimCert.pock 3163 [(3163,1,2,316339,PrimCert.small)]),(PrimCert.pock 19681 [(19681,1,2,109632,PrimCert.small)])),
  (54497,955,(PrimCert.pock 735354271738 [(2,1,2,367677135869,PrimCert.small),(10193,1,2,658924505211,PrimCert.small),(36071533,1,2,262901391087,(PrimCert.pock 143141 [(143141,1,2,33311481,PrimCert.small)]))]),(PrimCert.pock 735354271740 [(2,2,2,367677135870,PrimCert.small),(3,1,2,573633701143,PrimCert.small),(5,1,2,413249934217,PrimCert.small),(11,1,2,651052894928,PrimCert.small),(31,1,2,520849258089,PrimCert.small),(35941069,1,2,195235728883,(PrimCert.pock 6359 [(6359,1,2,2572694,PrimCert.small)]))])),
  (54539,760,(PrimCert.pock 310900921 [(4723,1,2,119557782339,PrimCert.small),(65827,1,2,115811140889,PrimCert.small)]),(PrimCert.pock 403529219 [(16001,1,2,37478272868,PrimCert.small),(25219,1,2,89216064885,PrimCert.small)])),
  (54581,256,(PrimCert.pock 30931 [(30931,1,2,34453183,PrimCert.small)]),(PrimCert.pock 30169 [(30169,1,2,116681199,PrimCert.small)])),
  (54629,232,(PrimCert.pock 1447 [(1447,1,2,261388,PrimCert.small)]),(PrimCert.pock 8311 [(8311,1,2,256773,PrimCert.small)])),
  (54917,472,(PrimCert.pock 639277 [(191,1,2,12022470578,PrimCert.small),(3347,1,2,7642002421,PrimCert.small)]),(PrimCert.pock 14815631 [(1297,1,2,6292521293,PrimCert.small),(11423,1,2,8607955516,PrimCert.small)])),
  (55049,232,(PrimCert.pock 26801 [(26801,1,2,1170322,PrimCert.small)]),(PrimCert.pock 83381 [(199,1,2,629769,PrimCert.small),(419,1,2,632488,PrimCert.small)])),
  (55217,175,(PrimCert.pock 25247 [(25247,1,2,243068032,PrimCert.small)]),(PrimCert.pock 35491 [(35491,1,2,43262434,PrimCert.small)])),
  (55331,322,(PrimCert.pock 100733 [(100733,1,2,1391289670,PrimCert.small)]),(PrimCert.pock 133723 [(133723,1,2,2274687148,PrimCert.small)])),
  (55337,406,(PrimCert.pock 67359727 [(7549,1,2,6436278137,PrimCert.small),(8923,1,2,3290487880,PrimCert.small)]),(PrimCert.pock 83264107 [(4933,1,2,3596064119,PrimCert.small),(16879,1,2,2981408292,PrimCert.small)])),
  (55439,55,(PrimCert.pock 4994959 [(1201,1,2,73247624,PrimCert.small),(4159,1,2,1157261402,PrimCert.small)]),(PrimCert.pock 2747227452 [(2,2,2,1373613726,PrimCert.small),(3,1,2,2010032824,PrimCert.small),(228935621,1,2,1585274352,(PrimCert.pock 369251 [(53,1,2,173742776,PrimCert.small),(6967,1,2,33780834,PrimCert.small)]))])),
  (55619,37,(PrimCert.pock 367882817 [(8389,1,2,2834218084,PrimCert.small),(43853,1,2,935282621,PrimCert.small)]),(PrimCert.pock 37731571 [(4951,1,2,1124049223,PrimCert.small),(7621,1,2,712730338,PrimCert.small)])),
  (55631,103,(PrimCert.pock 63079 [(63079,1,2,1968445577,PrimCert.small)]),(PrimCert.pock 2026980588 [(2,2,2,1013490294,PrimCert.small),(3,1,3,1007205235,PrimCert.small),(257,1,2,1316519751,PrimCert.small),(657257,1,2,757949065,(PrimCert.pock 2833 [(2833,1,2,612944,PrimCert.small)]))])),
  (55661,715,(PrimCert.pock 28159913 [(1999,1,2,175774810017,PrimCert.small),(14087,1,2,143196035072,PrimCert.small)]),(PrimCert.pock 5342873 [(29,2,2,123074059115,PrimCert.small),(6353,1,2,40919118864,PrimCert.small)]))
]

def chunk14 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (55817,292,(PrimCert.pock 299009 [(103,1,2,296918609,PrimCert.small),(2903,1,2,794624810,PrimCert.small)]),(PrimCert.pock 867126102 [(2,1,3,433563051,PrimCert.small),(3,1,2,669455536,PrimCert.small),(61,1,2,391258939,PrimCert.small),(2369197,1,2,277919612,(PrimCert.pock 21937 [(21937,1,2,1527547,PrimCert.small)]))])),
  (55901,994,(PrimCert.pock 1005557 [(7,1,2,121404293058,PrimCert.small),(143651,1,2,349985681789,PrimCert.small)]),(PrimCert.pock 110543977 [(1259,1,2,635237528975,PrimCert.small),(87803,1,2,701191491996,PrimCert.small)])),
  (55931,253,(PrimCert.pock 145657 [(113,1,2,19725709,PrimCert.small),(1289,1,2,12180300,PrimCert.small)]),(PrimCert.pock 3625241 [(541,1,2,26798141,PrimCert.small),(6701,1,2,34897455,PrimCert.small)])),
  (56039,2200,(PrimCert.pock 12102760 [(2,3,3,11443141425860,PrimCert.small),(5,1,2,13051679684370,PrimCert.small),(443,1,2,18251235771996,PrimCert.small),(683,1,2,17913228922590,PrimCert.small)]),(PrimCert.pock 22886282851722 [(2,1,2,11443141425861,PrimCert.small),(3,2,2,13223331865529,PrimCert.small),(7753,1,2,2893196779841,PrimCert.small),(163995893,1,2,5440360672237,(PrimCert.pock 40998973 [(5261,1,2,33396880,PrimCert.small),(7793,1,2,118483205,PrimCert.small)]))])),
  (56099,337,(PrimCert.pock 6208273 [(509,1,2,446490835,PrimCert.small),(12197,1,2,3036988380,PrimCert.small)]),(PrimCert.pock 112409 [(11,2,2,2067594709,PrimCert.small),(929,1,2,1164571039,PrimCert.small)])),
  (56207,1387,(PrimCert.pock 199644409 [(2273,1,2,2576356755663,PrimCert.small),(87833,1,2,2730060172178,PrimCert.small)]),(PrimCert.pock 3383472 [(2,4,5,1743893912616,PrimCert.small),(3,1,2,1131408654878,PrimCert.small),(70489,1,2,2090488412216,PrimCert.small)])),
  (56237,328,(PrimCert.pock 164782171 [(3329,1,2,2485662616,PrimCert.small),(49499,1,2,2260722893,PrimCert.small)]),(PrimCert.pock 3755719 [(11,2,2,523164973,PrimCert.small),(31039,1,2,1172146708,PrimCert.small)])),
  (56267,280,(PrimCert.pock 106679 [(107,1,2,442389810,PrimCert.small),(997,1,2,469575302,PrimCert.small)]),(PrimCert.pock 859421 [(673,1,2,409357274,PrimCert.small),(1277,1,2,374150552,PrimCert.small)])),
  (56477,442,(PrimCert.pock 39366529 [(5237,1,2,2545512328,PrimCert.small),(7517,1,2,19097610890,PrimCert.small)]),(PrimCert.pock 123651277 [(1709,1,2,3452825523,PrimCert.small),(72353,1,2,16771200777,PrimCert.small)])),
  (56501,223,(PrimCert.pock 142423 [(73,1,2,3372111,PrimCert.small),(1951,1,2,32947057,PrimCert.small)]),(PrimCert.pock 7523 [(7523,1,2,37571532,PrimCert.small)])),
  (56531,238,PrimCert.small,PrimCert.small),
  (56597,880,(PrimCert.pock 1575608 [(2,3,3,257620573844,PrimCert.small),(37,1,2,163614166248,PrimCert.small),(5323,1,2,289125056542,PrimCert.small)]),(PrimCert.pock 1074330 [(2,1,2,257620573845,PrimCert.small),(3,3,2,464282385129,PrimCert.small),(5,1,2,326689070642,PrimCert.small),(23,1,2,285975276729,PrimCert.small),(173,1,2,58254459471,PrimCert.small)])),
  (56711,247,(PrimCert.pock 21733 [(103,1,2,16626779,PrimCert.small),(211,1,2,7253324,PrimCert.small)]),(PrimCert.pock 9109 [(9109,1,2,14210897,PrimCert.small)])),
  (56807,3061,(PrimCert.pock 2844737837 [(311,1,2,41305424921882,PrimCert.small),(421,1,2,9706243294303,PrimCert.small),(21727,1,2,75619961858487,PrimCert.small)]),(PrimCert.pock 3707376557 [(34913,1,2,67068313842176,PrimCert.small),(106189,1,2,52633277832477,PrimCert.small)])),
  (56891,145,(PrimCert.pock 12863701 [(757,1,2,995416604,PrimCert.small),(16993,1,2,953141859,PrimCert.small)]),(PrimCert.pock 4045189 [(191,1,2,352325884,PrimCert.small),(21179,1,2,642556727,PrimCert.small)])),
  (56909,250,(PrimCert.pock 135911 [(135911,1,2,1656095,PrimCert.small)]),(PrimCert.pock 153233 [(31,1,2,19139610,PrimCert.small),(4943,1,2,5788732,PrimCert.small)])),
  (56921,2542,(PrimCert.pock 6447559 [(1583,1,2,5480477845486,PrimCert.small),(4073,1,2,15143397202002,PrimCert.small)]),(PrimCert.pock 7804797157 [(34843,1,2,20184547567686,PrimCert.small),(223999,1,2,3409523284843,PrimCert.small)])),
  (57191,121,(PrimCert.pock 228023 [(228023,1,2,1149755308,PrimCert.small)]),(PrimCert.pock 100583479 [(5039,1,2,411781432,PrimCert.small),(19961,1,2,1758573804,PrimCert.small)])),
  (57221,247,(PrimCert.pock 84407 [(84407,1,2,12142606,PrimCert.small)]),(PrimCert.pock 4181 [(37,1,2,1325930,PrimCert.small),(113,1,2,5285013,PrimCert.small)])),
  (57269,130,(PrimCert.pock 1629656290 [(2,1,2,814828145,PrimCert.small),(5,1,2,595298043,PrimCert.small),(162965629,1,2,211871248,(PrimCert.pock 215563 [(215563,1,2,18253984,PrimCert.small)]))]),(PrimCert.pock 12345881 [(1069,1,2,1097689335,PrimCert.small),(11549,1,2,903657226,PrimCert.small)])),
  (57329,667,(PrimCert.pock 77664299 [(2797,1,2,111371953546,PrimCert.small),(27767,1,2,149668871651,PrimCert.small)]),(PrimCert.pock 255446861 [(3623,1,2,143140459479,PrimCert.small),(70507,1,2,116813436808,PrimCert.small)])),
  (57347,247,(PrimCert.pock 1341049 [(461,1,2,11966452,PrimCert.small),(2909,1,2,5670024,PrimCert.small)]),(PrimCert.pock 5851 [(5851,1,2,2983158,PrimCert.small)])),
  (57527,478,(PrimCert.pock 829303 [(449,1,2,28394634036,PrimCert.small),(1847,1,2,2089065298,PrimCert.small)]),(PrimCert.pock 594901 [(97,1,2,5962982835,PrimCert.small),(6133,1,2,15521335893,PrimCert.small)])),
  (57557,10,(PrimCert.pock 3301306858 [(2,1,2,1650653429,PrimCert.small),(1650653429,1,2,1100435620,(PrimCert.pock 191669 [(191669,1,2,612060321,PrimCert.small)]))]),(PrimCert.pock 55021781 [(1303,1,2,2071839301,PrimCert.small),(42227,1,2,2980527998,PrimCert.small)])),
  (57791,427,(PrimCert.pock 11661439 [(17,2,2,11896605843,PrimCert.small),(40351,1,2,6366023975,PrimCert.small)]),(PrimCert.pock 8732947 [(89,1,2,14425206623,PrimCert.small),(98123,1,2,6151988833,PrimCert.small)])),
  (57899,2710,(PrimCert.pock 53088725015110 [(2,1,7,26544362507555,PrimCert.small),(5,1,2,50034042359671,PrimCert.small),(139,1,2,34275676454466,PrimCert.small),(38193327349,1,2,48756278873946,(PrimCert.pock 4075259 [(1907,1,2,6781940278,PrimCert.small),(2137,1,2,6007348209,PrimCert.small)]))]),(PrimCert.pock 12362312 [(2,3,5,26544362507556,PrimCert.small),(19,1,2,10027338253156,PrimCert.small),(81331,1,2,32218981070361,PrimCert.small)])),
  (58109,520,(PrimCert.pock 8666821 [(17,2,2,26648337380,PrimCert.small),(29989,1,2,725093537,PrimCert.small)]),(PrimCert.pock 119226109 [(827,1,2,35179823961,PrimCert.small),(144167,1,2,10056107832,PrimCert.small)])),
  (58151,1120,(PrimCert.pock 17887645889 [(97379,1,2,419101640812,PrimCert.small),(183691,1,2,1286842585558,PrimCert.small)]),(PrimCert.pock 1327458 [(2,1,2,715505835561,PrimCert.small),(3,1,2,1017102106502,PrimCert.small),(11,1,2,432505095404,PrimCert.small),(20113,1,2,248128258428,PrimCert.small)])),
  (58169,100,(PrimCert.pock 340213 [(521,1,2,1531599588,PrimCert.small),(653,1,2,1316967778,PrimCert.small)]),(PrimCert.pock 4249547 [(127,1,2,527487472,PrimCert.small),(33461,1,2,1966209392,PrimCert.small)])),
  (58229,2695,(PrimCert.pock 10773163 [(2281,1,2,32387134680873,PrimCert.small),(4723,1,2,51821142529829,PrimCert.small)]),(PrimCert.pock 13782072 [(2,3,5,25954542702156,PrimCert.small),(3,1,2,40229941826438,PrimCert.small),(151,1,2,31781656612983,PrimCert.small),(3803,1,2,7531755054205,PrimCert.small)])),
  (58367,241,PrimCert.small,PrimCert.small),
  (58391,133,(PrimCert.pock 143111 [(143111,1,2,94286711,PrimCert.small)]),(PrimCert.pock 276108823 [(7013,1,2,1489119448,PrimCert.small),(39371,1,2,65806941,PrimCert.small)])),
  (58439,265,(PrimCert.pock 408559 [(127,1,2,51134480,PrimCert.small),(3217,1,2,48015128,PrimCert.small)]),(PrimCert.pock 625721 [(521,1,2,116985412,PrimCert.small),(1201,1,2,129389699,PrimCert.small)])),
  (58451,31,(PrimCert.pock 11396897 [(1499,1,2,925540258,PrimCert.small),(7603,1,2,2410745045,PrimCert.small)]),(PrimCert.pock 233609 [(233609,1,2,1133736171,PrimCert.small)])),
  (58601,268,(PrimCert.pock 53113 [(53113,1,2,159386553,PrimCert.small)]),(PrimCert.pock 72311 [(167,1,2,44840596,PrimCert.small),(433,1,2,3687695,PrimCert.small)])),
  (58787,211,(PrimCert.pock 246391 [(246391,1,2,111463336,PrimCert.small)]),(PrimCert.pock 16091 [(16091,1,2,146842678,PrimCert.small)])),
  (58907,280,(PrimCert.pock 505289 [(439,1,2,56803267,PrimCert.small),(1151,1,2,87158254,PrimCert.small)]),(PrimCert.pock 118373 [(118373,1,2,38106000,PrimCert.small)])),
  (59009,70,(PrimCert.pock 2927783950 [(2,1,7,1463891975,PrimCert.small),(5,2,2,1516896427,PrimCert.small),(7,1,2,1065146864,PrimCert.small),(13,1,2,1117597450,PrimCert.small),(643469,1,2,454526015,(PrimCert.pock 2401 [(7,4,2,362713,PrimCert.small)]))]),(PrimCert.pock 2927783952 [(2,4,5,1463891976,PrimCert.small),(3,2,2,2195428928,PrimCert.small),(37,1,2,2183123927,PrimCert.small),(549509,1,2,2896815896,(PrimCert.pock 8081 [(8081,1,2,251886,PrimCert.small)]))])),
  (59021,247,(PrimCert.pock 30403 [(30403,1,2,918632,PrimCert.small)]),(PrimCert.pock 164683 [(164683,1,2,1135176,PrimCert.small)])),
  (59051,760,(PrimCert.pock 4114031 [(821,1,2,244489506024,PrimCert.small),(5011,1,2,225369757513,PrimCert.small)]),(PrimCert.pock 1892467 [(1087,1,2,1306178359,PrimCert.small),(1741,1,2,222792852457,PrimCert.small)])),
  (59207,232,(PrimCert.pock 103489 [(37,1,2,2993004,PrimCert.small),(2797,1,2,6463957,PrimCert.small)]),(PrimCert.pock 123833 [(123833,1,2,25460579,PrimCert.small)])),
  (59219,112,(PrimCert.pock 104297 [(104297,1,2,1426983277,PrimCert.small)]),(PrimCert.pock 3393389 [(353,1,2,2171283908,PrimCert.small),(9613,1,2,1255885215,PrimCert.small)])),
  (59357,448,(PrimCert.pock 2497371857 [(22973,1,2,18058906976,PrimCert.small),(108709,1,2,17045599272,PrimCert.small)]),(PrimCert.pock 202927 [(307,1,2,10973588958,PrimCert.small),(661,1,2,10422454874,PrimCert.small)])),
  (59417,772,(PrimCert.pock 574220 [(2,2,2,143952073130,PrimCert.small),(5,1,2,224323344430,PrimCert.small),(28711,1,2,287592120889,PrimCert.small)]),(PrimCert.pock 138282491 [(409,1,2,183809749543,PrimCert.small),(557,1,2,62987265075,PrimCert.small),(607,1,2,142439575076,PrimCert.small)])),
  (59441,232,(PrimCert.pock 788773 [(331,1,2,30379341,PrimCert.small),(2383,1,2,22125287,PrimCert.small)]),(PrimCert.pock 134833 [(109,1,2,192758,PrimCert.small),(1237,1,2,10257898,PrimCert.small)])),
  (59471,19,(PrimCert.pock 61339 [(61339,1,2,3091827339,PrimCert.small)]),(PrimCert.pock 29116601 [(41,2,2,1012335128,PrimCert.small),(17321,1,2,1625479125,PrimCert.small)])),
  (59627,2065,(PrimCert.pock 7210511 [(7,1,2,9038195478405,PrimCert.small),(11,2,2,2573915323701,PrimCert.small),(8513,1,2,5866800766091,PrimCert.small)]),(PrimCert.pock 34664008517 [(151397,1,2,2195955376887,PrimCert.small),(228961,1,2,9892510376738,PrimCert.small)])),
  (59669,112,(PrimCert.pock 1724197 [(89,1,2,1492297384,PrimCert.small),(19373,1,2,1668866000,PrimCert.small)]),(PrimCert.pock 879163 [(41,2,2,98215477,PrimCert.small),(523,1,2,476069956,PrimCert.small)]))
]

def chunk15 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (60089,232,(PrimCert.pock 24169 [(24169,1,2,22168347,PrimCert.small)]),(PrimCert.pock 167737 [(59,1,2,29884874,PrimCert.small),(2843,1,2,13354801,PrimCert.small)])),
  (60101,163,(PrimCert.pock 212873 [(212873,1,2,49332423,PrimCert.small)]),(PrimCert.pock 219437 [(219437,1,2,154547994,PrimCert.small)])),
  (60167,142,(PrimCert.pock 1032413 [(593,1,2,183046222,PrimCert.small),(1741,1,2,46236846,PrimCert.small)]),(PrimCert.pock 9525239 [(1013,1,2,790288009,PrimCert.small),(9403,1,2,1019301486,PrimCert.small)])),
  (60257,478,(PrimCert.pock 84731509 [(7507,1,2,25239218810,PrimCert.small),(11287,1,2,8699524619,PrimCert.small)]),(PrimCert.pock 173741 [(173741,1,2,11532387244,PrimCert.small)])),
  (60647,160,(PrimCert.pock 3337751 [(163,1,2,236614217,PrimCert.small),(20477,1,2,33958457,PrimCert.small)]),(PrimCert.pock 4549231 [(1319,1,2,1213349858,PrimCert.small),(3449,1,2,157981601,PrimCert.small)])),
  (60659,625,(PrimCert.pock 1321009 [(751,1,2,2849285445,PrimCert.small),(1759,1,2,108380849603,PrimCert.small)]),(PrimCert.pock 1175809 [(293,1,2,54674870947,PrimCert.small),(4013,1,2,96488189624,PrimCert.small)])),
  (60761,238,(PrimCert.pock 6689 [(6689,1,2,16430166,PrimCert.small)]),(PrimCert.pock 10541 [(83,1,2,12796856,PrimCert.small),(127,1,2,1969463,PrimCert.small)])),
  (60887,2962,(PrimCert.pock 1245016393 [(8147,1,2,65214962925938,PrimCert.small),(152819,1,2,26370173182545,PrimCert.small)]),(PrimCert.pock 8930588 [(2,2,2,37954324740606,PrimCert.small),(109,1,2,43373972736144,PrimCert.small),(20483,1,2,73251237153266,PrimCert.small)])),
  (60899,2242,(PrimCert.pock 24657828894466 [(2,1,2,12328914447233,PrimCert.small),(223,1,2,15645437162223,PrimCert.small),(3229,1,2,10149691853823,PrimCert.small),(17121899,1,2,21270202193833,(PrimCert.pock 231377 [(401,1,2,9470324,PrimCert.small),(577,1,2,5806307,PrimCert.small)]))]),(PrimCert.pock 8577937 [(877,1,2,3421482884251,PrimCert.small),(9781,1,2,15495761716971,PrimCert.small)])),
  (60917,40,(PrimCert.pock 116107 [(116107,1,2,3316486619,PrimCert.small)]),(PrimCert.pock 507721 [(71,1,3,120136768,PrimCert.small),(7151,1,2,3093805585,PrimCert.small)])),
  (61151,292,(PrimCert.pock 1710109 [(103,1,2,190670564,PrimCert.small),(16603,1,2,536039344,PrimCert.small)]),(PrimCert.pock 24527 [(24527,1,2,472475624,PrimCert.small)])),
  (61331,226,(PrimCert.pock 992125 [(5,3,2,24453163,PrimCert.small),(7937,1,2,56552019,PrimCert.small)]),(PrimCert.pock 100733 [(100733,1,2,35850511,PrimCert.small)])),
  (61379,1162,(PrimCert.pock 2599897 [(23,1,2,766977504013,PrimCert.small),(113039,1,2,1020097429033,PrimCert.small)]),(PrimCert.pock 1661172989388 [(2,2,2,830586494694,PrimCert.small),(3,1,2,602391546550,PrimCert.small),(11,1,2,287465879284,PrimCert.small),(1013,1,2,1367503668196,PrimCert.small),(12423143,1,2,922002438203,(PrimCert.pock 5233 [(5233,1,2,10898292,PrimCert.small)]))])),
  (61469,505,(PrimCert.pock 217157 [(217157,1,2,21929312545,PrimCert.small)]),(PrimCert.pock 37463925642 [(2,1,2,18731962821,PrimCert.small),(3,1,2,36983616422,PrimCert.small),(11,1,2,28855398548,PrimCert.small),(13,1,2,37343187598,PrimCert.small),(43664249,1,2,22772006109,(PrimCert.pock 92509 [(79,1,2,28268997,PrimCert.small),(1171,1,2,26031588,PrimCert.small)]))])),
  (61559,1252,(PrimCert.pock 2267870344276 [(2,2,2,1133935172138,PrimCert.small),(41,1,2,1438092538331,PrimCert.small),(13828477709,1,2,832235058892,(PrimCert.pock 15229601 [(1063,1,2,133847308,PrimCert.small),(14327,1,2,3914283134,PrimCert.small)]))]),(PrimCert.pock 446255479 [(6133,1,2,1055983223065,PrimCert.small),(72763,1,2,1383496875798,PrimCert.small)])),
  (61979,262,(PrimCert.pock 18311 [(18311,1,2,4777833,PrimCert.small)]),(PrimCert.pock 616979 [(11,2,2,6826266,PrimCert.small),(5099,1,2,32110340,PrimCert.small)])),
  (62129,175,(PrimCert.pock 1115171 [(157,1,2,811300817,PrimCert.small),(7103,1,2,31171936,PrimCert.small)]),(PrimCert.pock 1879739 [(251,1,2,615359773,PrimCert.small),(7489,1,2,770042148,PrimCert.small)])),
  (62141,400,(PrimCert.pock 106357 [(106357,1,2,2023437785,PrimCert.small)]),(PrimCert.pock 746173 [(59,1,2,2851891282,PrimCert.small),(12647,1,2,5520261899,PrimCert.small)])),
  (62189,2137,(PrimCert.pock 20291240978536 [(2,3,3,10145620489268,PrimCert.small),(11,1,2,10609253088553,PrimCert.small),(23,1,2,6720330765859,PrimCert.small),(10025316689,1,2,19504069102810,(PrimCert.pock 10025316688 [(2,4,3,5012658344,PrimCert.small),(626582293,1,2,557752417,(PrimCert.pock 240623 [(240623,1,2,80420276,PrimCert.small)]))]))]),(PrimCert.pock 185216797 [(2239,1,2,19709636913189,PrimCert.small),(82723,1,2,7387228934547,PrimCert.small)])),
  (62297,2146,(PrimCert.pock 11374909 [(7,3,2,15713456566927,PrimCert.small),(13,1,2,10831115035181,PrimCert.small),(2551,1,2,11631922200931,PrimCert.small)]),(PrimCert.pock 6129497 [(11,2,3,3390167361856,PrimCert.small),(179,1,2,20254278857407,PrimCert.small),(283,1,2,13152976303323,PrimCert.small)])),
  (62927,256,(PrimCert.pock 30389 [(30389,1,2,5897042,PrimCert.small)]),(PrimCert.pock 87271 [(197,1,2,4230047,PrimCert.small),(443,1,2,1114137,PrimCert.small)])),
  (62969,190,(PrimCert.pock 14438867 [(773,1,2,252505664,PrimCert.small),(18679,1,2,523525193,PrimCert.small)]),(PrimCert.pock 45371 [(59,1,2,424484695,PrimCert.small),(769,1,2,466685382,PrimCert.small)])),
  (62981,250,PrimCert.small,PrimCert.small),
  (62987,253,(PrimCert.pock 13568 [(2,8,3,522368,PrimCert.small),(53,1,2,719000,PrimCert.small)]),(PrimCert.pock 6449 [(6449,1,2,1014349,PrimCert.small)])),
  (63029,157,(PrimCert.pock 7835237 [(601,1,2,1463073192,PrimCert.small),(13037,1,2,203718337,PrimCert.small)]),(PrimCert.pock 1473024558 [(2,1,3,736512279,PrimCert.small),(3,1,11,1109984785,PrimCert.small),(23,1,2,1453719329,PrimCert.small),(10674091,1,2,166374341,(PrimCert.pock 16943 [(16943,1,2,6504402,PrimCert.small)]))])),
  (63197,211,(PrimCert.pock 28279 [(28279,1,2,99651780,PrimCert.small)]),(PrimCert.pock 29066099 [(2437,1,2,133479049,PrimCert.small),(11927,1,2,189320463,PrimCert.small)])),
  (63311,1132,(PrimCert.pock 67140239 [(6007,1,2,707380479823,PrimCert.small),(11177,1,2,347622223309,PrimCert.small)]),(PrimCert.pock 1682312111 [(14633,1,2,209603861250,PrimCert.small),(114967,1,2,85542997256,PrimCert.small)])),
  (63389,505,(PrimCert.pock 268061 [(181,1,2,25645195311,PrimCert.small),(1481,1,2,11686363621,PrimCert.small)]),(PrimCert.pock 213407 [(213407,1,2,14635703791,PrimCert.small)])),
  (63419,3292,(PrimCert.pock 18277148 [(2,2,2,58037868043658,PrimCert.small),(167,1,2,67644621465604,PrimCert.small),(27361,1,2,109051111617813,PrimCert.small)]),(PrimCert.pock 20219094 [(2,1,3,58037868043659,PrimCert.small),(3,2,2,18044654924415,PrimCert.small),(7,1,2,68332325780117,PrimCert.small),(37,1,2,103317538777805,PrimCert.small),(4337,1,2,47093222207023,PrimCert.small)])),
  (63587,82,(PrimCert.pock 3804001 [(1181,1,2,1157297480,PrimCert.small),(3221,1,2,51971892,PrimCert.small)]),(PrimCert.pock 224729 [(224729,1,2,2130753188,PrimCert.small)])),
  (63599,265,(PrimCert.pock 313601 [(53,1,2,6286841,PrimCert.small),(61,1,2,40645575,PrimCert.small),(97,1,2,21581757,PrimCert.small)]),(PrimCert.pock 41341 [(41341,1,2,37182974,PrimCert.small)])),
  (63647,2263,(PrimCert.pock 25108547 [(97,1,2,3259840051168,PrimCert.small),(313,1,2,3321126704211,PrimCert.small),(827,1,2,20682881008517,PrimCert.small)]),(PrimCert.pock 8135284 [(2,2,2,12789264391374,PrimCert.small),(23,1,2,2109846333882,PrimCert.small),(88427,1,2,13384150798629,PrimCert.small)]))
]

def chunk16 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (63689,262,(PrimCert.pock 5843 [(5843,1,2,14507950,PrimCert.small)]),(PrimCert.pock 28417 [(157,1,2,463198,PrimCert.small),(181,1,2,7732181,PrimCert.small)])),
  (63839,250,(PrimCert.pock 179317 [(179317,1,2,690625,PrimCert.small)]),(PrimCert.pock 6497 [(73,1,2,1437503,PrimCert.small),(89,1,2,668784,PrimCert.small)])),
  (64151,307,(PrimCert.pock 90588991 [(8663,1,2,450524646,PrimCert.small),(10457,1,2,351117247,PrimCert.small)]),(PrimCert.pock 31799 [(31799,1,2,459730852,PrimCert.small)])),
  (64187,2563,(PrimCert.pock 40409623 [(271,1,2,32459704251625,PrimCert.small),(149113,1,2,12993803793520,PrimCert.small)]),(PrimCert.pock 9197976 [(2,3,7,21156094435044,PrimCert.small),(3,1,2,8280285145889,PrimCert.small),(19,1,2,19226850160478,PrimCert.small),(23,1,2,28383372377723,PrimCert.small),(877,1,2,37902121406494,PrimCert.small)])),
  (64301,121,(PrimCert.pock 1988803 [(167,1,2,1582681384,PrimCert.small),(11909,1,2,1963566323,PrimCert.small)]),(PrimCert.pock 19572347 [(2393,1,2,1806043137,PrimCert.small),(8179,1,2,58954847,PrimCert.small)])),
  (64451,280,(PrimCert.pock 1216093 [(193,1,2,8051619,PrimCert.small),(6301,1,2,40454839,PrimCert.small)]),(PrimCert.pock 19571 [(19571,1,2,136393206,PrimCert.small)])),
  (64577,256,(PrimCert.pock 7187 [(7187,1,2,403216,PrimCert.small)]),(PrimCert.pock 9019 [(29,1,2,186492,PrimCert.small),(311,1,2,393753,PrimCert.small)])),
  (64661,193,(PrimCert.pock 55057 [(55057,1,2,366075407,PrimCert.small)]),(PrimCert.pock 85369 [(85369,1,2,535669604,PrimCert.small)])),
  (64781,292,(PrimCert.pock 21211 [(21211,1,2,327154712,PrimCert.small)]),(PrimCert.pock 38569 [(38569,1,2,367731795,PrimCert.small)])),
  (64877,253,(PrimCert.pock 2447 [(2447,1,2,221779,PrimCert.small)]),(PrimCert.pock 22167 [(3,3,3,681219,PrimCert.small),(821,1,2,636300,PrimCert.small)])),
  (64919,190,(PrimCert.pock 76547 [(41,1,2,151169772,PrimCert.small),(1867,1,2,263351598,PrimCert.small)]),(PrimCert.pock 356759 [(13,2,2,815630244,PrimCert.small),(2111,1,2,438732750,PrimCert.small)])),
  (65027,280,(PrimCert.pock 136309 [(136309,1,2,75627783,PrimCert.small)]),(PrimCert.pock 26261 [(26261,1,2,125985351,PrimCert.small)])),
  (65099,217,(PrimCert.pock 373687 [(73,1,2,206657790,PrimCert.small),(5119,1,2,322888808,PrimCert.small)]),(PrimCert.pock 324360318 [(2,1,3,162180159,PrimCert.small),(3,1,2,14706582,PrimCert.small),(53,1,2,158148462,PrimCert.small),(1020001,1,2,186448758,(PrimCert.pock 20000 [(2,5,7,510000,PrimCert.small),(5,4,2,655988,PrimCert.small)]))])),
  (65171,1219,(PrimCert.pock 180914521 [(7297,1,2,1943747478750,PrimCert.small),(24793,1,2,1173197204952,PrimCert.small)]),(PrimCert.pock 989531483 [(9923,1,2,1160344757948,PrimCert.small),(99721,1,2,1423728030903,PrimCert.small)])),
  (65267,58,(PrimCert.pock 3831981466 [(2,1,2,1915990733,PrimCert.small),(1559,1,2,1704132604,PrimCert.small),(1228987,1,2,427882361,(PrimCert.pock 2069 [(2069,1,2,622998,PrimCert.small)]))]),(PrimCert.pock 1573063 [(139,1,2,271813904,PrimCert.small),(11317,1,2,2665604730,PrimCert.small)])),
  (65447,247,(PrimCert.pock 19696090 [(2,1,2,9848045,PrimCert.small),(5,1,2,15111427,PrimCert.small),(1969609,1,2,11513453,(PrimCert.pock 82067 [(82067,1,2,1167655,PrimCert.small)]))]),(PrimCert.pock 126257 [(126257,1,2,15302820,PrimCert.small)])),
  (65519,307,(PrimCert.pock 24276859 [(941,1,2,397698901,PrimCert.small),(25799,1,2,76043280,PrimCert.small)]),(PrimCert.pock 799819 [(101,1,2,621790309,PrimCert.small),(7919,1,2,537060655,PrimCert.small)])),
  (65537,1426,(PrimCert.pock 398352593 [(6101,1,2,1844278358846,PrimCert.small),(65293,1,2,1787518216256,PrimCert.small)]),(PrimCert.pock 381029507 [(18401,1,2,2581544894178,PrimCert.small),(20707,1,2,2061137538212,PrimCert.small)])),
  (65579,1582,(PrimCert.pock 5939675752606 [(2,1,5,2969837876303,PrimCert.small),(25321,1,2,5875609005462,PrimCert.small),(117287543,1,2,3375365146165,(PrimCert.pock 569357 [(29,2,2,45150342,PrimCert.small),(677,1,2,51331926,PrimCert.small)]))]),(PrimCert.pock 5939675752608 [(2,5,29,2969837876304,PrimCert.small),(3,2,2,5818047145717,PrimCert.small),(13,1,2,4669185435893,PrimCert.small),(1586451857,1,2,4334436320815,(PrimCert.pock 9013931 [(557,1,2,1566063369,PrimCert.small),(16183,1,2,584137287,PrimCert.small)]))])),
  (65699,445,(PrimCert.pock 15634081 [(127,1,2,7432701640,PrimCert.small),(257,1,2,13261491759,PrimCert.small),(479,1,2,8482025484,PrimCert.small)]),(PrimCert.pock 265305617 [(2389,1,2,7884928282,PrimCert.small),(111053,1,2,10493593517,PrimCert.small)])),
  (65717,91,(PrimCert.pock 217979 [(217979,1,2,1171859231,PrimCert.small)]),(PrimCert.pock 9479581 [(193,1,2,1464883384,PrimCert.small),(49117,1,2,2206544271,PrimCert.small)])),
  (65729,175,(PrimCert.pock 409399 [(113,1,2,868169011,PrimCert.small),(3623,1,2,715417984,PrimCert.small)]),(PrimCert.pock 1232290992 [(2,4,5,616145496,PrimCert.small),(3,1,2,33341343,PrimCert.small),(59,1,2,853672038,PrimCert.small),(435131,1,2,290111349,(PrimCert.pock 821 [(821,1,2,104945,PrimCert.small)]))])),
  (65837,262,(PrimCert.pock 14867 [(14867,1,2,5471239,PrimCert.small)]),(PrimCert.pock 328313 [(569,1,2,7376885,PrimCert.small),(577,1,2,912345,PrimCert.small)])),
  (65927,3412,(PrimCert.pock 28520225 [(5,2,2,133798241649984,PrimCert.small),(67,1,2,29012329185527,PrimCert.small),(17027,1,2,103502983822474,PrimCert.small)]),(PrimCert.pock 27406479 [(3,1,2,89207140666414,PrimCert.small),(29,1,2,124101368654237,PrimCert.small),(199,1,2,127982863336860,PrimCert.small),(1583,1,2,23915105187669,PrimCert.small)])),
  (65981,289,(PrimCert.pock 19228243 [(3041,1,2,120549735,PrimCert.small),(6323,1,2,236326695,PrimCert.small)]),(PrimCert.pock 46403 [(7,2,2,40153642,PrimCert.small),(947,1,2,95806361,PrimCert.small)])),
  (66107,2608,(PrimCert.pock 9966548353 [(53693,1,2,22882542084284,PrimCert.small),(185621,1,2,11599798543658,PrimCert.small)]),(PrimCert.pock 249638087 [(11161,1,2,28710944945565,PrimCert.small),(22367,1,2,19971037102882,PrimCert.small)])),
  (66359,562,(PrimCert.pock 62242765786 [(2,1,2,31121382893,PrimCert.small),(127,1,2,41527979774,PrimCert.small),(245050259,1,2,6523277152,(PrimCert.pock 81629 [(81629,1,2,238668028,PrimCert.small)]))]),(PrimCert.pock 12559073 [(17,2,2,12563902377,PrimCert.small),(43457,1,2,447234039,PrimCert.small)])),
  (66569,1687,(PrimCert.pock 9805397 [(7,1,3,263659401235,PrimCert.small),(89,1,2,5253651418274,PrimCert.small),(15739,1,2,1481065445830,PrimCert.small)]),(PrimCert.pock 3904776 [(2,3,7,3862532180844,PrimCert.small),(3,2,2,1643257858082,PrimCert.small),(193,1,2,7607148999239,PrimCert.small),(281,1,2,7046968840787,PrimCert.small)])),
  (66749,307,(PrimCert.pock 885539 [(67,1,2,359052493,PrimCert.small),(13217,1,2,109472964,PrimCert.small)]),(PrimCert.pock 1909723 [(103,1,2,331664230,PrimCert.small),(18541,1,2,423165313,PrimCert.small)])),
  (66851,301,(PrimCert.pock 201451 [(201451,1,2,533877623,PrimCert.small)]),(PrimCert.pock 114229 [(114229,1,2,240343390,PrimCert.small)])),
  (66947,811,(PrimCert.pock 1154578 [(2,1,5,174506959943,PrimCert.small),(157,1,2,72335502990,PrimCert.small),(3677,1,2,112097751449,PrimCert.small)]),(PrimCert.pock 105378599 [(1091,1,2,289383423232,PrimCert.small),(96589,1,2,214415082405,PrimCert.small)])),
  (67139,1435,(PrimCert.pock 6726112937 [(44279,1,2,2671037728203,PrimCert.small),(151903,1,2,1246922898315,PrimCert.small)]),(PrimCert.pock 4096128 [(2,7,5,1984203316416,PrimCert.small),(3,1,2,1169405833912,PrimCert.small),(10667,1,2,541922035402,PrimCert.small)])),
  (67187,265,(PrimCert.pock 135731 [(135731,1,2,4790656,PrimCert.small)]),(PrimCert.pock 43951 [(43951,1,2,397940,PrimCert.small)])),
  (67211,316,(PrimCert.pock 42937 [(42937,1,2,883955011,PrimCert.small)]),(PrimCert.pock 929927 [(199,1,2,876078197,PrimCert.small),(4673,1,2,545458344,PrimCert.small)])),
  (67217,31,(PrimCert.pock 2194928783 [(33751,1,2,50991348,PrimCert.small),(65033,1,2,631889915,PrimCert.small)]),(PrimCert.pock 78977 [(78977,1,2,1998162458,PrimCert.small)])),
  (67271,262,(PrimCert.pock 14503 [(14503,1,2,560249,PrimCert.small)]),(PrimCert.pock 13093 [(13093,1,2,497377,PrimCert.small)])),
  (67409,265,(PrimCert.pock 18023 [(67,1,2,7774479,PrimCert.small),(269,1,2,7918942,PrimCert.small)]),(PrimCert.pock 28121 [(61,1,2,535253,PrimCert.small),(461,1,2,3111576,PrimCert.small)])),
  (67427,238,(PrimCert.pock 194437 [(127,1,2,46988510,PrimCert.small),(1531,1,2,94890964,PrimCert.small)]),(PrimCert.pock 2422361 [(1213,1,2,2410228,PrimCert.small),(1997,1,2,40858755,PrimCert.small)])),
  (67577,298,(PrimCert.pock 33461 [(33461,1,2,423413512,PrimCert.small)]),(PrimCert.pock 1462941 [(3,4,2,398017128,PrimCert.small),(18061,1,2,88969595,PrimCert.small)]))
]

def chunk17 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (67757,232,(PrimCert.pock 194128720 [(2,4,3,97064360,PrimCert.small),(5,1,2,65236472,PrimCert.small),(2426609,1,2,51710100,(PrimCert.pock 4099 [(4099,1,2,193249,PrimCert.small)]))]),(PrimCert.pock 60251 [(60251,1,2,141139793,PrimCert.small)])),
  (67931,3019,(PrimCert.pock 4406045857 [(1093,1,2,59752721601711,PrimCert.small),(1409,1,2,49850794972730,PrimCert.small),(2861,1,2,14940364423993,PrimCert.small)]),(PrimCert.pock 21029840 [(2,4,7,40918947873960,PrimCert.small),(5,1,2,52744616991846,PrimCert.small),(13,1,2,37014571494289,PrimCert.small),(73,1,2,80131405274344,PrimCert.small),(277,1,2,68517749402847,PrimCert.small)])),
  (68111,244,(PrimCert.pock 12007 [(12007,1,2,8503113,PrimCert.small)]),(PrimCert.pock 50021 [(50021,1,2,70057309,PrimCert.small)])),
  (68207,3892,(PrimCert.pock 451045391 [(2939,1,2,149619472483488,PrimCert.small),(153469,1,2,85798860011195,PrimCert.small)]),(PrimCert.pock 2933080817 [(751,1,2,208013658197087,PrimCert.small),(1181,1,2,76468903390421,PrimCert.small),(3307,1,2,125264247426912,PrimCert.small)])),
  (68279,1135,(PrimCert.pock 1488268244050 [(2,1,2,744134122025,PrimCert.small),(5,2,2,87326557892,PrimCert.small),(7,1,2,36017472434,PrimCert.small),(3461,1,2,1277162381127,PrimCert.small),(1228603,1,2,392660208056,(PrimCert.pock 2111 [(2111,1,2,834632,PrimCert.small)]))]),(PrimCert.pock 13780261519 [(100769,1,2,1435797243448,PrimCert.small),(136751,1,2,921896757842,PrimCert.small)])),
  (68447,3193,(PrimCert.pock 12201259 [(7,1,2,20613009882891,PrimCert.small),(31,1,2,9735328515971,PrimCert.small),(59,1,2,51702880341757,PrimCert.small),(953,1,2,92853741663133,PrimCert.small)]),(PrimCert.pock 3297707851 [(27791,1,2,55942704749872,PrimCert.small),(118661,1,2,87080475431014,PrimCert.small)])),
  (68489,505,(PrimCert.pock 24854057 [(229,1,2,5602285294,PrimCert.small),(108533,1,2,2660173992,PrimCert.small)]),(PrimCert.pock 4331053 [(281,1,2,17473905320,PrimCert.small),(15413,1,2,6184496925,PrimCert.small)])),
  (68711,130,(PrimCert.pock 2825663 [(151,1,2,1897711854,PrimCert.small),(18713,1,2,86499816,PrimCert.small)]),(PrimCert.pock 107599 [(107599,1,2,1320211125,PrimCert.small)])),
  (68819,340,(PrimCert.pock 21884623 [(1103,1,2,2142683994,PrimCert.small),(19841,1,2,339213845,PrimCert.small)]),(PrimCert.pock 46997 [(46997,1,2,520550733,PrimCert.small)])),
  (68879,3280,(PrimCert.pock 11395499 [(41,2,2,74505968784245,PrimCert.small),(6779,1,2,76977011865526,PrimCert.small)]),(PrimCert.pock 13382166 [(2,1,2,57132929606361,PrimCert.small),(3,1,3,85445412290760,PrimCert.small),(7,1,2,110367390917770,PrimCert.small),(29,1,2,65548958063114,PrimCert.small),(10987,1,2,92626773976366,PrimCert.small)])),
  (68897,208,(PrimCert.pock 46507 [(46507,1,2,443964109,PrimCert.small)]),(PrimCert.pock 31477 [(31477,1,2,654772536,PrimCert.small)])),
  (69029,1522,(PrimCert.pock 5051053978546 [(2,1,2,2525526989273,PrimCert.small),(36341,1,2,655422617567,PrimCert.small),(69495253,1,2,4690052368131,(PrimCert.pock 199699 [(17,2,2,69295228,PrimCert.small),(691,1,2,66786946,PrimCert.small)]))]),(PrimCert.pock 5051053978548 [(2,2,2,2525526989274,PrimCert.small),(3,1,2,1126739288068,PrimCert.small),(7561,1,2,1676414205139,PrimCert.small),(55670039,1,2,4904457706336,(PrimCert.pock 1465001 [(443,1,2,6324654,PrimCert.small),(3307,1,2,11748780,PrimCert.small)]))])),
  (69149,3310,(PrimCert.pock 20362337 [(23,1,2,64080127799561,PrimCert.small),(97,1,2,82444390040230,PrimCert.small),(9127,1,2,69218108874553,PrimCert.small)]),(PrimCert.pock 568174289 [(17,2,2,104653072454640,PrimCert.small),(283,1,2,32593695497059,PrimCert.small),(6947,1,2,72103561362728,PrimCert.small)])),
  (69191,262,(PrimCert.pock 29947 [(29947,1,2,103922,PrimCert.small)]),(PrimCert.pock 6239 [(17,1,2,223254,PrimCert.small),(367,1,2,104788,PrimCert.small)])),
  (69257,271,(PrimCert.pock 13487 [(13487,1,2,2673601,PrimCert.small)]),(PrimCert.pock 15857 [(101,1,2,7308461,PrimCert.small),(157,1,2,16919769,PrimCert.small)])),
  (69401,271,(PrimCert.pock 96011 [(67,1,2,10900143,PrimCert.small),(1433,1,2,5975223,PrimCert.small)]),(PrimCert.pock 48577 [(31,1,2,2448325,PrimCert.small),(1567,1,2,3311232,PrimCert.small)])),
  (69491,271,(PrimCert.pock 91781 [(91781,1,2,2920883,PrimCert.small)]),(PrimCert.pock 1300231 [(947,1,2,6721351,PrimCert.small),(1373,1,2,14147435,PrimCert.small)])),
  (69497,265,(PrimCert.pock 839 [(839,1,2,32719,PrimCert.small)]),(PrimCert.pock 12625 [(5,3,2,300749,PrimCert.small),(101,1,2,494906,PrimCert.small)])),
  (69737,355,(PrimCert.pock 207869 [(207869,1,2,735270703,PrimCert.small)]),(PrimCert.pock 350325 [(3,4,2,3166115865,PrimCert.small),(5,2,5,833423921,PrimCert.small),(173,1,2,2612462272,PrimCert.small)])),
  (69761,397,(PrimCert.pock 159119 [(159119,1,2,7189027015,PrimCert.small)]),(PrimCert.pock 882781 [(359,1,2,2786244327,PrimCert.small),(2459,1,2,4873296407,PrimCert.small)])),
  (69827,340,(PrimCert.pock 704969 [(89,3,2,1733568466,PrimCert.small)]),(PrimCert.pock 95801 [(95801,1,2,915146122,PrimCert.small)])),
  (69857,286,(PrimCert.pock 74317 [(74317,1,2,57399290,PrimCert.small)]),(PrimCert.pock 52559 [(13,2,2,55178276,PrimCert.small),(311,1,2,89448592,PrimCert.small)])),
  (69929,760,(PrimCert.pock 257729845000 [(2,3,3,128864922500,PrimCert.small),(5,4,2,219869941133,PrimCert.small),(51545969,1,2,241585283478,(PrimCert.pock 9733 [(9733,1,2,8592473,PrimCert.small)]))]),(PrimCert.pock 6136424881 [(33029,1,2,151104333551,PrimCert.small),(185789,1,2,76581460834,PrimCert.small)])),
  (70001,295,(PrimCert.pock 591463 [(461,1,2,162438069,PrimCert.small),(1283,1,2,49643456,PrimCert.small)]),(PrimCert.pock 152857 [(152857,1,2,221357222,PrimCert.small)])),
  (70121,253,(PrimCert.pock 73537 [(151,1,2,22413564,PrimCert.small),(487,1,2,36555744,PrimCert.small)]),(PrimCert.pock 200843 [(200843,1,2,31958321,PrimCert.small)])),
  (70139,487,(PrimCert.pock 40200319 [(1571,1,2,21758304110,PrimCert.small),(25589,1,2,17607687556,PrimCert.small)]),(PrimCert.pock 27899021388 [(2,2,2,13949510694,PrimCert.small),(3,1,2,22696322935,PrimCert.small),(7,1,2,18149909264,PrimCert.small),(857,1,2,8770514104,PrimCert.small),(387551,1,2,7087002663,(PrimCert.pock 8425 [(5,2,3,282938,PrimCert.small),(337,1,2,319289,PrimCert.small)]))])),
  (70181,259,(PrimCert.pock 686447 [(257,1,2,3750217,PrimCert.small),(2671,1,2,2595290,PrimCert.small)]),(PrimCert.pock 14561 [(14561,1,2,1307136,PrimCert.small)])),
  (70199,82,(PrimCert.pock 171757 [(171757,1,2,1941877449,PrimCert.small)]),(PrimCert.pock 47965187 [(5843,1,2,537672954,PrimCert.small),(8209,1,2,474939797,PrimCert.small)])),
  (70379,415,(PrimCert.pock 22069379 [(487,1,2,8763834570,PrimCert.small),(45317,1,2,2923847012,PrimCert.small)]),(PrimCert.pock 3443761 [(419,1,2,3217904719,PrimCert.small),(8219,1,2,9124746472,PrimCert.small)])),
  (70457,145,(PrimCert.pock 1715957 [(641,1,2,892195565,PrimCert.small),(2677,1,2,575814494,PrimCert.small)]),(PrimCert.pock 2088481 [(151,1,2,1131712338,PrimCert.small),(13831,1,2,513050463,PrimCert.small)])),
  (70487,76,(PrimCert.pock 1177591 [(211,1,2,2404132479,PrimCert.small),(5581,1,2,2266693119,PrimCert.small)]),(PrimCert.pock 362179 [(587,1,2,2115568588,PrimCert.small),(617,1,2,3783995751,PrimCert.small)])),
  (70571,265,PrimCert.small,PrimCert.small),
  (70619,475,(PrimCert.pock 2402686051 [(37717,1,2,808091130,PrimCert.small),(63703,1,2,20280914268,PrimCert.small)]),(PrimCert.pock 24026860512 [(2,5,5,12013430256,PrimCert.small),(3,2,2,23667707147,PrimCert.small),(17,1,2,13791002867,PrimCert.small),(4907447,1,2,12089692926,(PrimCert.pock 10531 [(10531,1,2,4722319,PrimCert.small)]))])),
  (70841,265,(PrimCert.pock 863 [(863,1,2,137252,PrimCert.small)]),(PrimCert.pock 9041 [(9041,1,2,241959,PrimCert.small)])),
  (70877,331,(PrimCert.pock 7264331 [(1181,1,2,951780159,PrimCert.small),(6151,1,2,1430567519,PrimCert.small)]),(PrimCert.pock 1619537 [(197,1,2,1435585172,PrimCert.small),(8221,1,2,830509495,PrimCert.small)])),
  (70919,445,(PrimCert.pock 50487299 [(1321,1,2,13613217150,PrimCert.small),(38219,1,2,8015229361,PrimCert.small)]),(PrimCert.pock 2692655947 [(27103,1,2,13945643144,PrimCert.small),(99349,1,2,14983563200,PrimCert.small)])),
  (70949,67,(PrimCert.pock 4416931666 [(2,1,2,2208465833,PrimCert.small),(7,1,2,2005771881,PrimCert.small),(97,1,2,481538875,PrimCert.small),(3252527,1,2,1856136775,(PrimCert.pock 3252526 [(2,1,5,1626263,PrimCert.small),(1626263,1,2,1084176,(PrimCert.pock 2549 [(2549,1,2,783677,PrimCert.small)]))]))]),(PrimCert.pock 4416931668 [(2,2,2,2208465834,PrimCert.small),(3,1,5,3329920985,PrimCert.small),(368077639,1,2,1904835489,(PrimCert.pock 368077638 [(2,1,3,184038819,PrimCert.small),(3,1,5,337397533,PrimCert.small),(61346273,1,2,169432564,(PrimCert.pock 152224 [(2,5,3,30673136,PrimCert.small),(67,1,2,8124617,PrimCert.small),(71,1,2,32171893,PrimCert.small)]))]))])),
  (70979,70,(PrimCert.pock 2712071 [(641,1,2,3711346586,PrimCert.small),(4231,1,2,3003758814,PrimCert.small)]),(PrimCert.pock 1410347 [(521,1,2,3576813784,PrimCert.small),(2707,1,2,1347482341,PrimCert.small)])),
  (70997,2281,(PrimCert.pock 4348919171 [(28057,1,2,25082887043518,PrimCert.small),(155003,1,2,6194800491443,PrimCert.small)]),(PrimCert.pock 2261467843 [(9587,1,2,711012439811,PrimCert.small),(235889,1,2,16192225769278,PrimCert.small)])),
  (71261,262,(PrimCert.pock 136979 [(136979,1,2,2024581,PrimCert.small)]),(PrimCert.pock 25943 [(25943,1,2,4042015,PrimCert.small)])),
  (71327,265,(PrimCert.pock 3337 [(47,1,2,1115364,PrimCert.small),(71,1,2,411218,PrimCert.small)]),(PrimCert.pock 2131 [(2131,1,2,80145,PrimCert.small)])),
  (71339,3922,(PrimCert.pock 165609259 [(53,1,2,100820388816900,PrimCert.small),(109,2,2,230092663941169,PrimCert.small),(263,1,2,139484030343707,PrimCert.small)]),(PrimCert.pock 1606621381 [(15739,1,2,225794868447549,PrimCert.small),(102079,1,2,29933623535560,PrimCert.small)])),
  (71387,265,(PrimCert.pock 1350508 [(2,2,2,675254,PrimCert.small),(337627,1,2,90034,(PrimCert.pock 18757 [(18757,1,2,215729,PrimCert.small)]))]),(PrimCert.pock 6431 [(59,1,2,1055575,PrimCert.small),(109,1,2,354262,PrimCert.small)])),
  (71411,256,(PrimCert.pock 123271 [(131,1,2,26527789,PrimCert.small),(941,1,2,7245809,PrimCert.small)]),(PrimCert.pock 12533 [(83,1,2,25731968,PrimCert.small),(151,1,2,34356209,PrimCert.small)])),
  (71471,280,(PrimCert.pock 171469 [(171469,1,2,20599740,PrimCert.small)]),(PrimCert.pock 150979 [(150979,1,2,22573856,PrimCert.small)])),
  (71549,292,(PrimCert.pock 271823 [(229,1,2,86220207,PrimCert.small),(1187,1,2,158984244,PrimCert.small)]),(PrimCert.pock 287617 [(11,2,2,117245012,PrimCert.small),(2377,1,2,102219047,PrimCert.small)]))
]

def chunk18 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (71711,283,(PrimCert.pock 54581 [(54581,1,2,24540579,PrimCert.small)]),(PrimCert.pock 19241 [(71,1,2,10930280,PrimCert.small),(271,1,2,60665871,PrimCert.small)])),
  (71807,262,(PrimCert.pock 4787 [(4787,1,2,1720344,PrimCert.small)]),(PrimCert.pock 34739 [(34739,1,2,2709026,PrimCert.small)])),
  (71879,2407,(PrimCert.pock 32738651935306 [(2,1,2,16369325967653,PrimCert.small),(17,1,2,18391915503103,PrimCert.small),(83,1,2,14799316551186,PrimCert.small),(11601223223,1,2,2524334056438,(PrimCert.pock 135077 [(135077,1,2,7104565254,PrimCert.small)]))]),(PrimCert.pock 77048801 [(601,1,2,586511368323,PrimCert.small),(128201,1,2,12093895996796,PrimCert.small)])),
  (72089,2680,(PrimCert.pock 541290391 [(17551,1,2,5415584099830,PrimCert.small),(30841,1,2,29193381912144,PrimCert.small)]),(PrimCert.pock 82944541 [(557,1,2,28269854920394,PrimCert.small),(148913,1,2,29131471379765,PrimCert.small)])),
  (72101,1753,(PrimCert.pock 13865864 [(2,3,3,4502724413108,PrimCert.small),(487,1,2,7079564310888,PrimCert.small),(3559,1,2,4507228899381,PrimCert.small)]),(PrimCert.pock 394042567 [(4993,1,2,1396072568263,PrimCert.small),(78919,1,2,4656010878857,PrimCert.small)])),
  (72167,1351,(PrimCert.pock 1771331 [(467,1,2,986763901387,PrimCert.small),(3793,1,2,2718221960526,PrimCert.small)]),(PrimCert.pock 28454890801 [(119953,1,2,2718259852083,PrimCert.small),(237217,1,2,340470422722,PrimCert.small)])),
  (72221,190,(PrimCert.pock 11861153 [(353,1,2,385998079,PrimCert.small),(33601,1,2,473707266,PrimCert.small)]),(PrimCert.pock 1304726832 [(2,4,5,652363416,PrimCert.small),(3,3,2,27181056,PrimCert.small),(3020201,1,2,725387073,(PrimCert.pock 15101 [(15101,1,2,1954126,PrimCert.small)]))])),
  (72227,307,(PrimCert.pock 821981 [(317,1,2,167841011,PrimCert.small),(2593,1,2,420243743,PrimCert.small)]),(PrimCert.pock 262429 [(17,1,2,135386491,PrimCert.small),(43,1,2,141632432,PrimCert.small),(359,1,2,175186286,PrimCert.small)])),
  (72251,211,(PrimCert.pock 29383 [(29383,1,2,701587260,PrimCert.small)]),(PrimCert.pock 81943 [(81943,1,2,680368050,PrimCert.small)])),
  (72269,280,(PrimCert.pock 16781 [(97,1,2,10893714,PrimCert.small),(173,1,2,12069991,PrimCert.small)]),(PrimCert.pock 569537 [(239,1,2,1234311,PrimCert.small),(2383,1,2,22785359,PrimCert.small)])),
  (72467,247,(PrimCert.pock 690979 [(281,1,2,18277580,PrimCert.small),(2459,1,2,73052385,PrimCert.small)]),(PrimCert.pock 76507 [(76507,1,2,33707639,PrimCert.small)])),
  (72647,373,(PrimCert.pock 5068643 [(419,1,2,78421584,PrimCert.small),(12097,1,2,3226152995,PrimCert.small)]),(PrimCert.pock 78059 [(78059,1,2,2085908401,PrimCert.small)])),
  (72671,277,(PrimCert.pock 58813 [(103,1,2,10996088,PrimCert.small),(571,1,2,12043966,PrimCert.small)]),(PrimCert.pock 48151 [(179,1,2,10214425,PrimCert.small),(269,1,2,6090075,PrimCert.small)])),
  (72869,307,(PrimCert.pock 5315171 [(269,1,2,393672386,PrimCert.small),(19759,1,2,333803658,PrimCert.small)]),(PrimCert.pock 1410817 [(239,1,2,279138982,PrimCert.small),(5903,1,2,211615800,PrimCert.small)])),
  (73037,466,(PrimCert.pock 9054179 [(67,1,2,10197831899,PrimCert.small),(337,1,2,16589532534,PrimCert.small),(401,1,2,4048587855,PrimCert.small)]),(PrimCert.pock 149767 [(149767,1,2,7827111215,PrimCert.small)])),
  (73061,211,(PrimCert.pock 1115797 [(419,1,2,427567015,PrimCert.small),(2663,1,2,373610325,PrimCert.small)]),(PrimCert.pock 3992803 [(167,1,2,242885968,PrimCert.small),(23909,1,2,254504791,PrimCert.small)])),
  (73361,253,(PrimCert.pock 84421 [(84421,1,2,69099934,PrimCert.small)]),(PrimCert.pock 14576693 [(3253,1,2,86880608,PrimCert.small),(4481,1,2,39114895,PrimCert.small)])),
  (73607,505,(PrimCert.pock 43079177 [(2111,1,2,24788162102,PrimCert.small),(20407,1,2,25387128709,PrimCert.small)]),(PrimCert.pock 9883631 [(929,1,2,26662767857,PrimCert.small),(10639,1,2,8498253560,PrimCert.small)])),
  (73679,1495,(PrimCert.pock 307532359 [(2113,1,2,1504393552486,PrimCert.small),(145543,1,2,1169934006701,PrimCert.small)]),(PrimCert.pock 77101349 [(13,2,2,620677087797,PrimCert.small),(503,1,2,1421698735187,PrimCert.small),(907,1,2,1050724662342,PrimCert.small)])),
  (73847,226,(PrimCert.pock 525881 [(37,1,2,51373225,PrimCert.small),(61,1,2,512418152,PrimCert.small),(233,1,2,65762757,PrimCert.small)]),(PrimCert.pock 732371 [(109,1,2,370909108,PrimCert.small),(6719,1,2,406365343,PrimCert.small)])),
  (74099,277,(PrimCert.pock 123521 [(149,1,2,2506041,PrimCert.small),(829,1,2,3150928,PrimCert.small)]),(PrimCert.pock 60677 [(47,1,2,2026546,PrimCert.small),(1291,1,2,1128983,PrimCert.small)])),
  (74159,232,(PrimCert.pock 37483 [(37483,1,2,164729654,PrimCert.small)]),(PrimCert.pock 28921 [(28921,1,2,250207849,PrimCert.small)])),
  (74201,286,(PrimCert.pock 7681 [(7681,1,2,36609044,PrimCert.small)]),(PrimCert.pock 1030077 [(3,8,3,39863306,PrimCert.small),(157,1,2,25593881,PrimCert.small)])),
  (74381,247,(PrimCert.pock 17881063 [(3323,1,2,51273994,PrimCert.small),(5381,1,2,30262046,PrimCert.small)]),(PrimCert.pock 22329 [(3,3,2,116972504,PrimCert.small),(827,1,2,23442584,PrimCert.small)])),
  (74411,274,(PrimCert.pock 31607 [(31607,1,2,81218,PrimCert.small)]),(PrimCert.pock 36875 [(5,4,2,366555,PrimCert.small),(59,1,2,69210,PrimCert.small)])),
  (74507,256,(PrimCert.pock 25087 [(25087,1,2,19830688,PrimCert.small)]),(PrimCert.pock 33617 [(33617,1,2,23115996,PrimCert.small)])),
  (74609,322,(PrimCert.pock 36037 [(36037,1,2,597451409,PrimCert.small)]),(PrimCert.pock 845355948 [(2,2,2,422677974,PrimCert.small),(3,1,3,177636278,PrimCert.small),(70446329,1,2,222125275,(PrimCert.pock 166147 [(166147,1,2,13166303,PrimCert.small)]))])),
  (74717,622,(PrimCert.pock 26552653 [(1747,1,2,38414682360,PrimCert.small),(15199,1,2,1577688775,PrimCert.small)]),(PrimCert.pock 92280527 [(433,1,2,15113987646,PrimCert.small),(213119,1,2,23962370865,PrimCert.small)])),
  (74729,280,(PrimCert.pock 336913 [(103,1,2,4795920,PrimCert.small),(3271,1,2,8115155,PrimCert.small)]),(PrimCert.pock 42379 [(42379,1,2,8279109,PrimCert.small)])),
  (74759,130,(PrimCert.pock 11543669 [(257,1,2,2703186165,PrimCert.small),(44917,1,2,2988187508,PrimCert.small)]),(PrimCert.pock 402557 [(59,1,2,778678377,PrimCert.small),(6823,1,2,2492508268,PrimCert.small)])),
  (75011,277,(PrimCert.pock 14759 [(14759,1,2,375579,PrimCert.small)]),(PrimCert.pock 11097 [(3,4,2,935722,PrimCert.small),(137,1,2,2341939,PrimCert.small)])),
  (75167,232,(PrimCert.pock 56099 [(56099,1,2,345780910,PrimCert.small)]),(PrimCert.pock 43961 [(43961,1,2,310626704,PrimCert.small)])),
  (75209,520,(PrimCert.pock 2898625 [(5,3,2,29748357975,PrimCert.small),(23189,1,2,9947695032,PrimCert.small)]),(PrimCert.pock 2487239 [(227,1,2,2105195184,PrimCert.small),(10957,1,2,3091422184,PrimCert.small)])),
  (75389,97,(PrimCert.pock 1409767 [(557,1,2,4299356783,PrimCert.small),(2531,1,2,3155731302,PrimCert.small)]),(PrimCert.pock 588451 [(353,1,2,215397896,PrimCert.small),(1667,1,2,1820314586,PrimCert.small)])),
  (75401,289,(PrimCert.pock 8209 [(8209,1,2,59410142,PrimCert.small)]),(PrimCert.pock 75787 [(75787,1,2,36052294,PrimCert.small)])),
  (75539,292,(PrimCert.pock 762709 [(821,1,2,5803913,PrimCert.small),(929,1,2,10351704,PrimCert.small)]),(PrimCert.pock 69439 [(69439,1,2,28375165,PrimCert.small)]))
]

def chunk19 : List (ℕ × ℕ × PrimCert × PrimCert) := [
  (75617,1531,(PrimCert.pock 2545937 [(17,1,2,2041396697953,PrimCert.small),(31,1,2,2570027541392,PrimCert.small),(4831,1,2,1234769807542,PrimCert.small)]),(PrimCert.pock 71810759 [(5749,1,2,3308553282043,PrimCert.small),(12491,1,2,3714571858583,PrimCert.small)])),
  (75707,376,(PrimCert.pock 378017 [(61,1,2,234176687,PrimCert.small),(6197,1,2,4191652153,PrimCert.small)]),(PrimCert.pock 718736323 [(15473,1,2,3679567932,PrimCert.small),(46451,1,2,3393541010,PrimCert.small)])),
  (75989,7,(PrimCert.pock 5766883606 [(2,1,5,2883441803,PrimCert.small),(11,1,2,5426239688,PrimCert.small),(262131073,1,2,1577641575,(PrimCert.pock 110464 [(2,7,5,131065536,PrimCert.small),(863,1,2,222724007,PrimCert.small)]))]),(PrimCert.pock 240286817 [(12289,1,2,5660835522,PrimCert.small),(19553,1,2,2649742970,PrimCert.small)])),
  (76001,292,(PrimCert.pock 147937 [(147937,1,2,47047596,PrimCert.small)]),(PrimCert.pock 529651 [(673,1,2,46231597,PrimCert.small),(787,1,2,22828858,PrimCert.small)])),
  (76079,325,(PrimCert.pock 872966440 [(2,3,3,436483220,PrimCert.small),(5,1,7,865209697,PrimCert.small),(21824161,1,2,209696693,(PrimCert.pock 76576 [(2,5,11,10912080,PrimCert.small),(2393,1,2,20696815,PrimCert.small)]))]),(PrimCert.pock 2049217 [(587,1,2,215542402,PrimCert.small),(3491,1,2,591070588,PrimCert.small)])),
  (76157,490,(PrimCert.pock 13438653869 [(106823,1,2,4477844574,PrimCert.small),(125803,1,2,24353025099,PrimCert.small)]),(PrimCert.pock 447955129 [(17839,1,2,6218505501,PrimCert.small),(25111,1,2,6656244222,PrimCert.small)])),
  (76259,1840,(PrimCert.pock 3735320 [(2,3,3,5475868928060,PrimCert.small),(5,1,2,536900375891,PrimCert.small),(93383,1,2,4906263165641,PrimCert.small)]),(PrimCert.pock 134896877 [(2221,1,2,379236465380,PrimCert.small),(60737,1,2,4885906313531,PrimCert.small)])),
  (76367,340,(PrimCert.pock 350143 [(337,1,2,364723093,PrimCert.small),(1039,1,2,1243976591,PrimCert.small)]),(PrimCert.pock 51307621 [(2843,1,2,452847570,PrimCert.small),(18047,1,2,780857331,PrimCert.small)])),
  (76421,148,(PrimCert.pock 62539 [(62539,1,2,74982162,PrimCert.small)]),(PrimCert.pock 29138269 [(1867,1,2,1277112777,PrimCert.small),(15607,1,2,1035768360,PrimCert.small)])),
  (76541,394,(PrimCert.pock 7683503 [(139,1,2,1619327331,PrimCert.small),(167,1,2,1470721882,PrimCert.small),(331,1,2,5863192010,PrimCert.small)]),(PrimCert.pock 34405019 [(11,3,2,4224554329,PrimCert.small),(25849,1,2,2017074216,PrimCert.small)])),
  (76649,397,(PrimCert.pock 116471 [(116471,1,2,5216026367,PrimCert.small)]),(PrimCert.pock 6388423 [(479,1,2,6044817359,PrimCert.small),(13337,1,2,3901735831,PrimCert.small)])),
  (76829,385,(PrimCert.pock 126173 [(126173,1,2,1972444092,PrimCert.small)]),(PrimCert.pock 283188289 [(7523,1,2,2328051841,PrimCert.small),(37643,1,2,575647516,PrimCert.small)])),
  (76871,277,PrimCert.small,PrimCert.small),
  (76961,112,(PrimCert.pock 7009375 [(5,5,3,3451593895,PrimCert.small),(2243,1,2,102745180,PrimCert.small)]),(PrimCert.pock 548447 [(491,1,2,2919676085,PrimCert.small),(1117,1,2,2603228645,PrimCert.small)])),
  (77237,223,(PrimCert.pock 34395013 [(1543,1,2,172487675,PrimCert.small),(22291,1,2,247923465,PrimCert.small)]),(PrimCert.pock 56101 [(56101,1,2,34666701,PrimCert.small)])),
  (77261,271,(PrimCert.pock 7333 [(7333,1,2,11293265,PrimCert.small)]),(PrimCert.pock 70496 [(2,5,5,7296336,PrimCert.small),(2203,1,2,11671609,PrimCert.small)])),
  (77267,1876,(PrimCert.pock 118296601 [(10453,1,2,6229009581068,PrimCert.small),(11317,1,2,7696813733356,PrimCert.small)]),(PrimCert.pock 7618063 [(631,1,2,1949521134699,PrimCert.small),(12073,1,2,1496436304995,PrimCert.small)])),
  (77417,286,(PrimCert.pock 124519 [(239,1,2,3947641,PrimCert.small),(521,1,2,2340883,PrimCert.small)]),(PrimCert.pock 34739 [(34739,1,2,18894275,PrimCert.small)])),
  (77477,568,(PrimCert.pock 804469 [(67,1,2,6405954956,PrimCert.small),(12007,1,2,12539636232,PrimCert.small)]),(PrimCert.pock 32414807 [(967,1,2,1404775374,PrimCert.small),(33521,1,2,5929009122,PrimCert.small)])),
  (77489,202,(PrimCert.pock 118907 [(118907,1,2,268162000,PrimCert.small)]),(PrimCert.pock 227483 [(109,1,2,208951079,PrimCert.small),(2087,1,2,693126347,PrimCert.small)])),
  (77549,520,(PrimCert.pock 1379507 [(661,1,2,25806423969,PrimCert.small),(2087,1,2,13226750916,PrimCert.small)]),(PrimCert.pock 23749367 [(1297,1,2,18697481630,PrimCert.small),(18311,1,2,8972622555,PrimCert.small)])),
  (77687,232,(PrimCert.pock 81349 [(81349,1,2,401334403,PrimCert.small)]),(PrimCert.pock 569443002 [(2,1,2,284721501,PrimCert.small),(3,1,3,529755616,PrimCert.small),(211,1,2,361761571,PrimCert.small),(449797,1,2,447274620,(PrimCert.pock 37483 [(37483,1,2,188047,PrimCert.small)]))])),
  (77711,217,(PrimCert.pock 852461 [(269,1,2,399396776,PrimCert.small),(3169,1,2,57560649,PrimCert.small)]),(PrimCert.pock 2264993 [(233,1,2,542481289,PrimCert.small),(9721,1,2,60247981,PrimCert.small)])),
  (78137,637,(PrimCert.pock 17482529 [(751,1,2,1691321772,PrimCert.small),(23279,1,2,357559725,PrimCert.small)]),(PrimCert.pock 167200511 [(787,1,2,65022396490,PrimCert.small),(212453,1,2,41523482110,PrimCert.small)])),
  (78191,280,PrimCert.small,PrimCert.small),
  (78437,175,(PrimCert.pock 67234927 [(1433,1,2,1494099226,PrimCert.small),(46919,1,2,2174824470,PrimCert.small)]),(PrimCert.pock 2875456 [(2,6,7,1142993760,PrimCert.small),(179,1,2,69582977,PrimCert.small),(251,1,2,265230400,PrimCert.small)])),
  (78509,280,PrimCert.small,PrimCert.small),
  (78539,2125,(PrimCert.pock 6423280 [(2,4,3,9843866086760,PrimCert.small),(5,1,3,4534995569131,PrimCert.small),(17,1,2,17090051232861,PrimCert.small),(4723,1,2,12003761161181,PrimCert.small)]),(PrimCert.pock 8265537 [(3,3,2,7576004028627,PrimCert.small),(7,1,2,5577536907171,PrimCert.small),(101,1,2,12788750918876,PrimCert.small),(433,1,2,10343744802138,PrimCert.small)])),
  (78569,262,(PrimCert.pock 30649 [(30649,1,2,53756431,PrimCert.small)]),(PrimCert.pock 148576 [(2,5,7,49252944,PrimCert.small),(4643,1,2,96052831,PrimCert.small)])),
  (78779,1192,(PrimCert.pock 1801192148416 [(2,6,3,900596074208,PrimCert.small),(28143627319,1,2,1432645831081,(PrimCert.pock 1563534851 [(13963,1,2,12478350922,PrimCert.small),(111977,1,2,26088755511,PrimCert.small)]))]),(PrimCert.pock 378560771 [(2999,1,2,1025950269557,PrimCert.small),(126229,1,2,1067230491252,PrimCert.small)])),
  (78887,97,(PrimCert.pock 117679 [(117679,1,2,4394677740,PrimCert.small)]),(PrimCert.pock 124753 [(124753,1,2,2238482026,PrimCert.small)])),
  (78977,115,(PrimCert.pock 122453 [(122453,1,2,828192192,PrimCert.small)]),(PrimCert.pock 72055427 [(5179,1,2,3473195467,PrimCert.small),(13913,1,2,3879358487,PrimCert.small)])),
  (79151,253,(PrimCert.pock 193649 [(193649,1,2,214134761,PrimCert.small)]),(PrimCert.pock 12737801 [(2081,1,2,141635580,PrimCert.small),(6121,1,2,83193778,PrimCert.small)])),
  (79229,280,(PrimCert.pock 4297 [(4297,1,2,538444,PrimCert.small)]),(PrimCert.pock 947 [(947,1,2,610660,PrimCert.small)])),
  (79397,343,(PrimCert.pock 71023 [(71023,1,2,206535946,PrimCert.small)]),(PrimCert.pock 60967327 [(2083,1,2,45302678,PrimCert.small),(29269,1,2,575392116,PrimCert.small)])),
  (79559,445,(PrimCert.pock 4717376 [(2,6,3,7017096800,PrimCert.small),(73709,1,2,10049646269,PrimCert.small)]),(PrimCert.pock 16356869 [(487,1,2,2103054229,PrimCert.small),(33587,1,2,581956076,PrimCert.small)]))
]

def allChunks : List (ℕ × ℕ × PrimCert × PrimCert) :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19

-- === ENGINE 1: powMod (fuel 50) ===

lemma powModFuel_spec (m : ℕ) (hm : 0 < m) :
    ∀ (fuel b e acc : ℕ), e < 2 ^ fuel →
      powModFuel m fuel b e acc = (acc * b ^ e) % m
  | 0, b, e, acc, he => by
      have he0 : e = 0 := by omega
      subst he0
      simp [powModFuel]
  | fuel + 1, b, e, acc, he => by
      unfold powModFuel
      by_cases he0 : e = 0
      · subst he0; simp
      · have hne : (e == 0) = false := beq_false_of_ne he0
        rw [if_neg (by simp [hne])]
        have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
        rw [powModFuel_spec m hm fuel ((b * b) % m) (e / 2) _ hlt]
        have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        by_cases hodd : e % 2 = 1
        · have hodd_b : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
          rw [if_pos hodd_b]
          calc (((acc * b) % m) * ((b * b) % m) ^ (e / 2)) % m
              = ((acc * b) * (b * b) ^ (e / 2)) % m := by
                  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
            _ = (acc * (b ^ (2 * (e / 2) + 1))) % m := by
                  congr 1; rw [pow_add, pow_one, pow_mul, sq]; ring
            _ = (acc * b ^ e) % m := by rw [← hodd, ← hdiv]
        · have heven : e % 2 = 0 := by omega
          have hodd_b : (e % 2 == 1) = false := beq_false_of_ne (by omega)
          rw [if_neg (by simp [hodd_b])]
          calc (acc * ((b * b) % m) ^ (e / 2)) % m
              = (acc * (b * b) ^ (e / 2)) % m := by
                  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
            _ = (acc * b ^ (2 * (e / 2) + 0)) % m := by
                  congr 1; rw [add_zero, pow_mul, sq]
            _ = (acc * b ^ e) % m := by rw [← heven, ← hdiv]

lemma powMod_spec {a e m : ℕ} (hm : 0 < m) (he : e < 2 ^ 50) :
    powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModFuel_spec m hm 50 (a % m) e 1 he, one_mul, ← Nat.pow_mod]

-- === ENGINE 2: small primes up to 250000 ===

set_option maxRecDepth 20000 in
lemma smallPrimes503_complete :
    ∀ p : ℕ, p < 504 → p.Prime → p ∈ smallPrimes503 := by
  have h : (List.range 504).all (fun p => !decide (Nat.Prime p) || smallPrimes503.contains p) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.contains_eq_mem, decide_eq_true_eq] at h
  intro p hp hpr
  rcases h p hp with hnp | hmem
  · exact absurd hpr hnp
  · exact hmem

lemma prime_of_isPrimeSmall {n : ℕ} (hn : n < 250001) (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hlt : n.minFac < 504 := by nlinarith
  have hmem := smallPrimes503_complete n.minFac hlt hp
  rcases h.2 n.minFac hmem with hbad | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

-- === ENGINE 3: Pocklington (inline PrimCert, Bezout inverse) ===

lemma isStrictIncQ_pairwise :
    ∀ ws : List (ℕ × ℕ × ℕ × ℕ × PrimCert),
      isStrictIncQ ws = true → ws.Pairwise (fun x y => x.1 < y.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
      simp only [isStrictIncQ, Bool.and_eq_true, Nat.blt_eq] at h
      have ih := isStrictIncQ_pairwise (b :: rest) h.2
      rw [List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hc')

lemma prodQPow_dvd_of_all_dvd (M : ℕ) :
    ∀ ws : List (ℕ × ℕ × ℕ × ℕ × PrimCert),
      ws.Pairwise (fun x y => x.1 < y.1) →
      (∀ w ∈ ws, w.1.Prime ∧ w.1 ^ w.2.1 ∣ M) →
      prodQPow ws ∣ M
  | [], _, _ => one_dvd M
  | (q, e, a, inv, sub) :: rest, hpw, hall => by
      rw [List.pairwise_cons] at hpw
      have hq := hall (q, e, a, inv, sub) (by simp)
      have hrest := prodQPow_dvd_of_all_dvd M rest hpw.2 (fun w hw => hall w (by simp [hw]))
      have hcop : Nat.Coprime (q ^ e) (prodQPow rest) := by
        clear hrest
        induction rest with
        | nil => simp [prodQPow]
        | cons b bs ih =>
            simp only [prodQPow]
            have hqb : q < b.1 := hpw.1 b (by simp)
            have hbp : b.1.Prime := (hall b (by simp)).1
            have hcop_qb : Nat.Coprime q b.1 :=
              (hq.1.coprime_iff_not_dvd).mpr (fun hd => by
                rcases hbp.eq_one_or_self_of_dvd q hd with h1 | h2
                · exact hq.1.ne_one h1
                · omega)
            have h1 : Nat.Coprime (q ^ e) (b.1 ^ b.2.1) := hcop_qb.pow e b.2.1
            have h2 := ih ⟨fun w hw => hpw.1 w (by simp [hw]), (List.pairwise_cons.mp hpw.2).2⟩
              (fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact hall (q, e, a, inv, sub) (by simp)
                · exact hall w (by simp [hw']))
            exact h1.mul_right h2
      exact hcop.mul_dvd_of_dvd_of_dvd hq.2 hrest

lemma pow_dvd_of_dvd_not_div {M d q e : ℕ} (hq : q.Prime) (hM : M ≠ 0)
    (hqM : q ∣ M) (hdM : d ∣ M) (hqe : q ^ e ∣ M) (hnot : ¬ d ∣ M / q) : q ^ e ∣ d := by
  have hd0 : d ≠ 0 := fun h0 => hM (by simpa [h0] using hdM)
  have hdiv0 : M / q ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hqM
    rw [h0, mul_zero] at this
    exact hM this.symm
  have hfac_le : d.factorization q ≤ M.factorization q :=
    (Nat.factorization_le_iff_dvd hd0 hM).mpr hdM q
  have hqe_le : e ≤ M.factorization q := by
    have := (Nat.factorization_le_iff_dvd (pow_ne_zero e hq.ne_zero) hM).mpr hqe q
    simpa [hq.factorization_pow] using this
  have hge : M.factorization q ≤ d.factorization q := by
    by_contra hlt
    push Not at hlt
    apply hnot
    rw [← Nat.factorization_le_iff_dvd hd0 hdiv0]
    intro r
    rw [Nat.factorization_div hqM, Finsupp.tsub_apply]
    by_cases hrq : r = q
    · subst hrq; rw [hq.factorization_self]; omega
    · rw [hq.factorization, Finsupp.single_eq_of_ne hrq, tsub_zero]
      exact (Nat.factorization_le_iff_dvd hd0 hM).mpr hdM r
  have he_le_d : e ≤ d.factorization q := le_trans hqe_le hge
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero e hq.ne_zero) hd0]
  intro r
  by_cases hrq : r = q
  · subst hrq; simpa [hq.factorization_pow] using he_le_d
  · rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization, Finsupp.single_eq_of_ne hrq]
    simp

lemma pocklington_one_factor {N p q e a inv : ℕ}
    (hp : p.Prime) (hpN : p ∣ N) (hN1 : 1 < N) (hN50 : N < 1125899906842624)
    (he0 : 0 < e) (hqp : q.Prime) (hqe_mod : (N - 1) % (q ^ e) = 0)
    (hpow1 : powMod a (N - 1) N = 1)
    (hr0 : 0 < powMod a ((N - 1) / q) N)
    (hinv_mod : ((powMod a ((N - 1) / q) N - 1) * inv) % N = 1) :
    q ^ e ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hNpos : 0 < N := by omega
  have hN1_lt : N - 1 < 2 ^ 50 := by omega
  have hdiv_lt : (N - 1) / q < 2 ^ 50 := lt_of_le_of_lt (Nat.div_le_self _ _) hN1_lt
  rw [powMod_spec hNpos hN1_lt] at hpow1
  have hqe : q ^ e ∣ N - 1 := Nat.dvd_of_mod_eq_zero hqe_mod
  have hqN1 : q ∣ N - 1 := dvd_trans (dvd_pow_self q (by omega : e ≠ 0)) hqe
  have haN1 : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 : (a ^ (N - 1) : ℕ) % p = 1 % p := by
      have hmod := congrArg (· % p) hpow1
      rwa [Nat.mod_mod_of_dvd _ hpN] at hmod
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h1
    simpa [Nat.cast_pow] using hcast
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : N - 1 ≠ 0)] at haN1
    exact zero_ne_one haN1
  have ha_ord_dvd_N1 : orderOf (a : ZMod p) ∣ N - 1 :=
    orderOf_dvd_of_pow_eq_one haN1
  have ha_ord_dvd_p1 : orderOf (a : ZMod p) ∣ p - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    have := ZMod.pow_card_sub_one_eq_one ha0
    simpa [ZMod.card] using this
  have hnot_div : ¬ orderOf (a : ZMod p) ∣ (N - 1) / q := by
    intro hdvd
    have hpow_q : (a : ZMod p) ^ ((N - 1) / q) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd
    set r := powMod a ((N - 1) / q) N
    have hr_eq : r = a ^ ((N - 1) / q) % N := powMod_spec hNpos hdiv_lt
    have hr_mod : r % p = a ^ ((N - 1) / q) % p := by
      rw [hr_eq, Nat.mod_mod_of_dvd _ hpN]
    have hr_zmod : (r : ZMod p) = 1 := by
      have hcast := (ZMod.natCast_eq_natCast_iff r (a ^ ((N - 1) / q)) p).mpr hr_mod
      rw [hcast, Nat.cast_pow]
      exact hpow_q
    have hdvd_r1 : p ∣ r - 1 := by
      have hsub : ((r - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hr0, Nat.cast_one, hr_zmod, sub_self]
      exact (ZMod.natCast_eq_zero_iff (r - 1) p).mp hsub
    have hdvd_prod : p ∣ (r - 1) * inv := dvd_mul_of_dvd_left hdvd_r1 inv
    have hdvd_mod : p ∣ ((r - 1) * inv) % N := by
      have hdiv := Nat.div_add_mod ((r - 1) * inv) N
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpN _)).mp (hdiv.symm ▸ hdvd_prod)
    rw [hinv_mod] at hdvd_mod
    exact hp.not_dvd_one hdvd_mod
  have hqe_ord : q ^ e ∣ orderOf (a : ZMod p) :=
    pow_dvd_of_dvd_not_div hqp (by omega) hqN1 ha_ord_dvd_N1 hqe hnot_div
  exact dvd_trans hqe_ord ha_ord_dvd_p1

mutual
  lemma checkPrimCert_prime :
      ∀ (N : ℕ) (c : PrimCert), checkPrimCert N c = true → N.Prime
    | N, PrimCert.small, h => by
        simp only [checkPrimCert, Bool.and_eq_true, Nat.blt_eq] at h
        exact prime_of_isPrimeSmall h.1 h.2
    | N, PrimCert.pock F ws, h => by
        simp only [checkPrimCert, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨hN1, hN50⟩, _⟩, hNltF2⟩, hinc⟩, hFeq⟩, hws⟩
        by_contra hnp
        have hp : N.minFac.Prime := Nat.minFac_prime (by omega : N ≠ 1)
        have hpN : N.minFac ∣ N := Nat.minFac_dvd N
        have hsq : N.minFac * N.minFac ≤ N := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        have hpw := isStrictIncQ_pairwise ws hinc
        have hall := checkWS_valid N N.minFac hp hpN hN1 hN50 ws hws
        have hF_dvd : F ∣ N.minFac - 1 := by
          rw [hFeq]
          exact prodQPow_dvd_of_all_dvd (N.minFac - 1) ws hpw hall
        have hF_le : F ≤ N.minFac - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hF_dvd
        have hF_lt : F < N.minFac := by have := hp.two_le; omega
        nlinarith

  lemma checkWS_valid (N p : ℕ) (hp : p.Prime) (hpN : p ∣ N)
      (hN1 : 1 < N) (hN50 : N < 1125899906842624) :
      ∀ ws : List (ℕ × ℕ × ℕ × ℕ × PrimCert), checkWS N ws = true →
        ∀ w ∈ ws, w.1.Prime ∧ w.1 ^ w.2.1 ∣ p - 1
    | [], _, _, hw => by simp at hw
    | (q, e, a, inv, sub) :: rest, h, w, hw => by
        simp only [checkWS, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨he0, _⟩, hqe_mod⟩, hsub⟩, hpow1⟩, hr0, hinv_mod⟩, hrest⟩
        rcases List.mem_cons.mp hw with rfl | hwr
        · have hqp : q.Prime := checkPrimCert_prime q sub hsub
          exact ⟨hqp, pocklington_one_factor hp hpN hN1 hN50 he0 hqp hqe_mod hpow1 hr0 hinv_mod⟩
        · exact checkWS_valid N p hp hpN hN1 hN50 rest hrest w hwr
end

-- === ENGINE 4: LINEAR SIEVE WALK & ENTRY VALIDITY ===

lemma hasSmallDiv_not_prime {n : ℕ} (h : hasSmallDiv n = true) : ¬ n.Prime := by
  simp only [hasSmallDiv, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨d, hd_mem, hd_lt, hd_mod⟩ := h
  have hd_gt1 : 1 < d := by
    have : sievePrimes6.all (fun x => Nat.blt 1 x) = true := by decide
    simp only [List.all_eq_true, Nat.blt_eq] at this
    exact this d hd_mem
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_mod) with h1 | h2 <;> omega

lemma sieveWalk_sound :
    ∀ (fuel k : ℕ) (ps : List ℕ),
      checkSieveWalk k fuel ps = true →
      ∀ j : ℕ, k ≤ j → j < k + fuel → IsLesserTwin (6 * j + 5) → (6 * j + 5) ∈ ps
  | 0, _, _, _, _, h1, h2, _ => by omega
  | fuel + 1, k, [], h, j, hj1, hj2, htw => by
      simp only [checkSieveWalk, Bool.and_eq_true, Bool.or_eq_true] at h
      by_cases hjk : j = k
      · subst hjk
        rcases h.1 with hd1 | hd2
        · exact absurd htw.1 (hasSmallDiv_not_prime hd1)
        · exact absurd htw.2 (hasSmallDiv_not_prime hd2)
      · exact sieveWalk_sound fuel (k + 1) [] h.2 j (by omega) (by omega) htw
  | fuel + 1, k, q :: qs, h, j, hj1, hj2, htw => by
      unfold checkSieveWalk at h
      by_cases hpeq : ((6 * k + 5) == q) = true
      · rw [if_pos hpeq] at h
        by_cases hjk : j = k
        · subst hjk
          simp [beq_iff_eq.mp hpeq]
        · exact List.mem_cons_of_mem q (sieveWalk_sound fuel (k + 1) qs h j (by omega) (by omega) htw)
      · rw [if_neg hpeq] at h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        by_cases hjk : j = k
        · subst hjk
          rcases h.1 with hd1 | hd2
          · exact absurd htw.1 (hasSmallDiv_not_prime hd1)
          · exact absurd htw.2 (hasSmallDiv_not_prime hd2)
        · exact sieveWalk_sound fuel (k + 1) (q :: qs) h.2 j (by omega) (by omega) htw

lemma formulaVal_eq (p B : ℕ) :
    (((p : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat = formulaVal p B := by
  unfold formulaVal
  by_cases h : p < B * B
  · have hb : Nat.blt p (B * B) = true := Nat.blt_eq.mpr h
    rw [if_pos hb]
    have hle : p ≤ B * B := le_of_lt h
    have hcast : ((p : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ) =
        (((B * B - p) * (B * B - p) + B : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hle]
      ring
    rw [hcast, Int.toNat_natCast]
  · have hle : B * B ≤ p := by omega
    have hb : Nat.blt p (B * B) = false := by
      cases hv : Nat.blt p (B * B)
      · rfl
      · exact absurd (Nat.blt_eq.mp hv) h
    rw [if_neg (by simp [hb])]
    have hcast : ((p : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ) =
        (((p - B * B) * (p - B * B) + B : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hle]
      ring
    rw [hcast, Int.toNat_natCast]

lemma entry_of_mem_map {l : List (ℕ × ℕ × PrimCert × PrimCert)} {p : ℕ}
    (hvalid : l.all checkEntry = true) (hmem : p ∈ l.map Prod.fst) :
    ∃ B : ℕ, 0 < B ∧ IsLesserTwin ((((p : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat) := by
  obtain ⟨⟨p', B, c1, c2⟩, hx, rfl⟩ := List.mem_map.mp hmem
  have hchk := List.all_eq_true.mp hvalid (p', B, c1, c2) hx
  simp only [checkEntry, Bool.and_eq_true, Nat.blt_eq] at hchk
  refine ⟨B, hchk.1.1.2, ?_⟩
  rw [formulaVal_eq]
  exact ⟨checkPrimCert_prime _ _ hchk.1.2, checkPrimCert_prime _ _ hchk.2⟩

-- === 20 INDEPENDENT DECIDE VERIFICATIONS ===

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk0 : (chunk0.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk0 : checkSieveWalk 0 663 (chunk0.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk1 : (chunk1.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk1 : checkSieveWalk 663 663 (chunk1.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk2 : (chunk2.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk2 : checkSieveWalk 1326 663 (chunk2.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk3 : (chunk3.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk3 : checkSieveWalk 1989 663 (chunk3.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk4 : (chunk4.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk4 : checkSieveWalk 2652 663 (chunk4.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk5 : (chunk5.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk5 : checkSieveWalk 3315 663 (chunk5.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk6 : (chunk6.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk6 : checkSieveWalk 3978 663 (chunk6.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk7 : (chunk7.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk7 : checkSieveWalk 4641 663 (chunk7.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk8 : (chunk8.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk8 : checkSieveWalk 5304 663 (chunk8.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk9 : (chunk9.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk9 : checkSieveWalk 5967 663 (chunk9.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk10 : (chunk10.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk10 : checkSieveWalk 6630 663 (chunk10.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk11 : (chunk11.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk11 : checkSieveWalk 7293 663 (chunk11.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk12 : (chunk12.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk12 : checkSieveWalk 7956 663 (chunk12.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk13 : (chunk13.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk13 : checkSieveWalk 8619 663 (chunk13.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk14 : (chunk14.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk14 : checkSieveWalk 9282 663 (chunk14.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk15 : (chunk15.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk15 : checkSieveWalk 9945 663 (chunk15.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk16 : (chunk16.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk16 : checkSieveWalk 10608 663 (chunk16.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk17 : (chunk17.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk17 : checkSieveWalk 11271 663 (chunk17.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk18 : (chunk18.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk18 : checkSieveWalk 11934 663 (chunk18.map Prod.fst) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma valid_chunk19 : (chunk19.all checkEntry) = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma sieve_chunk19 : checkSieveWalk 12597 663 (chunk19.map Prod.fst) = true := by decide

lemma all_append_true {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h₁ : l₁.all p = true) (h₂ : l₂.all p = true) : (l₁ ++ l₂).all p = true := by
  rw [List.all_append, h₁, h₂]; rfl

lemma allChunks_valid : allChunks.all checkEntry = true :=
  all_append_true (all_append_true (all_append_true (all_append_true
  (all_append_true (all_append_true (all_append_true (all_append_true
  (all_append_true (all_append_true (all_append_true (all_append_true
  (all_append_true (all_append_true (all_append_true (all_append_true
  (all_append_true (all_append_true (all_append_true valid_chunk0 valid_chunk1)
    valid_chunk2) valid_chunk3) valid_chunk4) valid_chunk5) valid_chunk6)
    valid_chunk7) valid_chunk8) valid_chunk9) valid_chunk10) valid_chunk11)
    valid_chunk12) valid_chunk13) valid_chunk14) valid_chunk15) valid_chunk16)
    valid_chunk17) valid_chunk18) valid_chunk19

def allPs : List ℕ := 3 :: allChunks.map Prod.fst

def isStrictIncN : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictIncN (b :: rest)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma allPs_meta : allPs.length = 1000 ∧ isStrictIncN allPs = true := by decide

lemma isStrictIncN_pairwise :
    ∀ l : List ℕ, isStrictIncN l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
      simp only [isStrictIncN, Bool.and_eq_true, Nat.blt_eq] at h
      have ih := isStrictIncN_pairwise (b :: rest) h.2
      rw [List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hc')

lemma count_ge_1000 :
    1000 ≤ @Nat.count IsLesserTwin (Classical.decPred IsLesserTwin) 79560 := by
  classical
  have hlen : allPs.length = 1000 := allPs_meta.1
  have hpw : allPs.Pairwise (· < ·) := isStrictIncN_pairwise allPs allPs_meta.2
  have hnodup : allPs.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hpw.imp fun h => ne_of_lt h
  let S : Finset ℕ := allPs.toFinset
  have hScard : S.card = 1000 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hsub : S ⊆ (Finset.range 79560).filter IsLesserTwin := by
    intro p hp
    have hmem : p ∈ allPs := List.mem_toFinset.mp hp
    rcases List.mem_cons.mp hmem with rfl | htail
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), by decide, by decide⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp htail
      have hchk := List.all_eq_true.mp allChunks_valid e he
      simp only [checkEntry, Bool.and_eq_true, Nat.blt_eq] at hchk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hchk.1.1.1.1.1, ?_⟩
      exact ⟨prime_of_isPrimeSmall (by omega) hchk.1.1.1.1.2,
             prime_of_isPrimeSmall (by omega) hchk.1.1.1.2⟩
  rw [Nat.count_eq_card_filter_range]
  have hle := Finset.card_le_card hsub
  rw [hScard] at hle
  exact hle

lemma lesserTwin_mod_six {p : ℕ} (hp : IsLesserTwin p) (hp3 : p ≠ 3) : p % 6 = 5 := by
  rcases hp with ⟨hp1, hp2⟩
  have hp_ne2 : p ≠ 2 := by
    intro h; subst h; exact absurd hp2 (by decide)
  have hp_odd : p % 2 = 1 := hp1.eq_two_or_odd.resolve_left hp_ne2
  have hp_nd3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp1.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · omega
    · exact hp3 h2.symm
  have hp2_nd3 : (p + 2) % 3 ≠ 0 := by
    intro h0
    rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · omega
    · have := hp1.two_le; omega
  have h6 : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
  have hlt6 : p % 6 < 6 := Nat.mod_lt p (by decide)
  rcases (by omega : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5)
    with h | h | h | h | h | h <;> omega

lemma twin_has_B {p : ℕ} (hp_lt : p < 79560) (hp : IsLesserTwin p) :
    ∃ B : ℕ, 0 < B ∧ IsLesserTwin ((((p : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat) := by
  by_cases hp3 : p = 3
  · subst hp3
    exact ⟨1, by decide, by decide, by decide⟩
  have hmod := lesserTwin_mod_six hp hp3
  set k := p / 6
  have hk : k < 13260 := by omega
  have hp_eq : 6 * k + 5 = p := by omega
  by_cases h0 : k < 663
  · exact hp_eq ▸ entry_of_mem_map valid_chunk0 (sieveWalk_sound 663 0 _ sieve_chunk0 k (by omega) h0 (hp_eq.symm ▸ hp))
  by_cases h1 : k < 1326
  · exact hp_eq ▸ entry_of_mem_map valid_chunk1 (sieveWalk_sound 663 663 _ sieve_chunk1 k (by omega) h1 (hp_eq.symm ▸ hp))
  by_cases h2 : k < 1989
  · exact hp_eq ▸ entry_of_mem_map valid_chunk2 (sieveWalk_sound 663 1326 _ sieve_chunk2 k (by omega) h2 (hp_eq.symm ▸ hp))
  by_cases h3 : k < 2652
  · exact hp_eq ▸ entry_of_mem_map valid_chunk3 (sieveWalk_sound 663 1989 _ sieve_chunk3 k (by omega) h3 (hp_eq.symm ▸ hp))
  by_cases h4 : k < 3315
  · exact hp_eq ▸ entry_of_mem_map valid_chunk4 (sieveWalk_sound 663 2652 _ sieve_chunk4 k (by omega) h4 (hp_eq.symm ▸ hp))
  by_cases h5 : k < 3978
  · exact hp_eq ▸ entry_of_mem_map valid_chunk5 (sieveWalk_sound 663 3315 _ sieve_chunk5 k (by omega) h5 (hp_eq.symm ▸ hp))
  by_cases h6 : k < 4641
  · exact hp_eq ▸ entry_of_mem_map valid_chunk6 (sieveWalk_sound 663 3978 _ sieve_chunk6 k (by omega) h6 (hp_eq.symm ▸ hp))
  by_cases h7 : k < 5304
  · exact hp_eq ▸ entry_of_mem_map valid_chunk7 (sieveWalk_sound 663 4641 _ sieve_chunk7 k (by omega) h7 (hp_eq.symm ▸ hp))
  by_cases h8 : k < 5967
  · exact hp_eq ▸ entry_of_mem_map valid_chunk8 (sieveWalk_sound 663 5304 _ sieve_chunk8 k (by omega) h8 (hp_eq.symm ▸ hp))
  by_cases h9 : k < 6630
  · exact hp_eq ▸ entry_of_mem_map valid_chunk9 (sieveWalk_sound 663 5967 _ sieve_chunk9 k (by omega) h9 (hp_eq.symm ▸ hp))
  by_cases h10 : k < 7293
  · exact hp_eq ▸ entry_of_mem_map valid_chunk10 (sieveWalk_sound 663 6630 _ sieve_chunk10 k (by omega) h10 (hp_eq.symm ▸ hp))
  by_cases h11 : k < 7956
  · exact hp_eq ▸ entry_of_mem_map valid_chunk11 (sieveWalk_sound 663 7293 _ sieve_chunk11 k (by omega) h11 (hp_eq.symm ▸ hp))
  by_cases h12 : k < 8619
  · exact hp_eq ▸ entry_of_mem_map valid_chunk12 (sieveWalk_sound 663 7956 _ sieve_chunk12 k (by omega) h12 (hp_eq.symm ▸ hp))
  by_cases h13 : k < 9282
  · exact hp_eq ▸ entry_of_mem_map valid_chunk13 (sieveWalk_sound 663 8619 _ sieve_chunk13 k (by omega) h13 (hp_eq.symm ▸ hp))
  by_cases h14 : k < 9945
  · exact hp_eq ▸ entry_of_mem_map valid_chunk14 (sieveWalk_sound 663 9282 _ sieve_chunk14 k (by omega) h14 (hp_eq.symm ▸ hp))
  by_cases h15 : k < 10608
  · exact hp_eq ▸ entry_of_mem_map valid_chunk15 (sieveWalk_sound 663 9945 _ sieve_chunk15 k (by omega) h15 (hp_eq.symm ▸ hp))
  by_cases h16 : k < 11271
  · exact hp_eq ▸ entry_of_mem_map valid_chunk16 (sieveWalk_sound 663 10608 _ sieve_chunk16 k (by omega) h16 (hp_eq.symm ▸ hp))
  by_cases h17 : k < 11934
  · exact hp_eq ▸ entry_of_mem_map valid_chunk17 (sieveWalk_sound 663 11271 _ sieve_chunk17 k (by omega) h17 (hp_eq.symm ▸ hp))
  by_cases h18 : k < 12597
  · exact hp_eq ▸ entry_of_mem_map valid_chunk18 (sieveWalk_sound 663 11934 _ sieve_chunk18 k (by omega) h18 (hp_eq.symm ▸ hp))
  exact hp_eq ▸ entry_of_mem_map valid_chunk19 (sieveWalk_sound 663 12597 _ sieve_chunk19 k (by omega) hk (hp_eq.symm ▸ hp))

end A099742Cert

theorem OMA.solution : OMA.R_oeis_a099742_R1.H1 := by
  classical
  intro n hn1 hn1000
  have hcnt : n - 1 < @Nat.count OMA.S_oeis_a099742.IsLesserTwin
      (Classical.decPred OMA.S_oeis_a099742.IsLesserTwin) 79560 :=
    lt_of_lt_of_le (by omega) A099742Cert.count_ge_1000
  have hlt : OMA.S_oeis_a099742.lesserTwin n < 79560 := by
    unfold OMA.S_oeis_a099742.lesserTwin
    exact Nat.nth_lt_of_lt_count hcnt
  have hmem : OMA.S_oeis_a099742.IsLesserTwin (OMA.S_oeis_a099742.lesserTwin n) := by
    unfold OMA.S_oeis_a099742.lesserTwin
    apply Nat.nth_mem
    intro hf
    refine lt_of_lt_of_le hcnt ?_
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro x hx
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  exact A099742Cert.twin_has_B hlt hmem
