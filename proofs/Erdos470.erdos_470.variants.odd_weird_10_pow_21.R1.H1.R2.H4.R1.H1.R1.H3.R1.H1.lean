import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1
import Mathlib
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Thirteen excesses for a primitive abundant integer with ten odd prime factors

If a prefix contains one of the listed divisor witnesses, removing its excess from the
proper divisors gives a pseudoperfect representation. Otherwise the remaining ordered
prime powers must satisfy the multiplicative divisor-sum equation. The finite verifier
uses the primitive-deficiency bound, increasing prime lower bounds and exact cofactor
congruences. The final declarations check the finite table and every numeric case in
the kernel. The sorted factorization setup follows the accepted parent reduction.
-/

section
namespace W9061584.Search

/-- Fixed branch primes. The evaluator rejects a proof attempt that exhausts this table. -/
structure PrimeTableData where
  size : ℕ

def primes : PrimeTableData := ⟨901⟩

def primeLookupWord (j : ℕ) : ℕ :=
  if j = 0 then 0x1a80bc056029012807c03a017009804401a00b0038014006002 else
  if j = 1 then 0x4181fc0e206d035819c0ca06102c814c09e049023810c07a03b else
  if j < 29 then
    if j < 15 then
      if j < 8 then
        if j < 5 then
          if j < 3 then
            0x6f834c18e0c506082fc16a0b3056829c14609d04b8254116089
          else
            if j < 4 then
              0x9b84cc24a11b08c845421e10d08384041f60f107783a41ca0e3
            else
              0xcc864431a1850bf85ec2ea16f0b385842ba15b0a8852c27a139
        else
          if j < 6 then
            0xfb87cc3d61e70ef874c39e1cd0e487043761b70d886bc34a1a3
          else
            if j < 7 then
              0x132897c4b2257128892c48223b11c88cc45a22310e882c4121fd
            else
              0x1678b1457a2b31558a945422951498a3450e28314089dc4d6269
      else
        if j < 11 then
          if j < 9 then
            0x19d8cdc66a32b1948c746263051808be45ea2ef1738b8c5ba2d7
          else
            if j < 10 then
              0x1d68ea47423971c78e2c6ee3731b88db46be35b1ac8d5468e33d
            else
              0x20c903c8124071fe8fec7ea3f11f28f7c7ae3d11e58f1c7723b3
        else
          if j < 13 then
            if j < 12 then
              0x24592048fe46923191748aa44f224911488643f216909c84a41b
            else
              0x28193fc9fa4eb270935499e4cd263930497a4b1254928c93a493
          else
            if j < 14 then
              0x2c79604aee5652ae955caa252f294949ca3651728a9444a16509
            else
              0x2f3976cbaa5d12e7972cb925bf2d996b4b565a72cf9664b2a593
    else
      if j < 22 then
        if j < 18 then
          if j < 16 then
            0x3299934c9264732098f4c5e62b311987cc2e611306981cbf65f3
          else
            if j < 17 then
              0x3699b34d8a6bb35c9ab4d466a134e9a14d0667f33c9994cb6655
            else
              0x3aa9d44e9e74b3a29cdce4e71f3899c24dfa6fb37b9bc4dbe6d9
        else
          if j < 20 then
            if j < 19 then
              0x3e99f3cf9a7c93e19eecf6a79f3ce9e34f167793b99db4ec2757
            else
              0x428a10507e833414a09d04682140aa03d00a7f73f69facfc27db
          else
            if j < 21 then
              0x46da32d1868bf45ea2b514a89f44da20d0e286942fa1750b2853
            else
              0x4a4a50d26a92f495a49524691d483a4151f28f5477a3a51c28dd
      else
        if j < 25 then
          if j < 23 then
            0x4e3a6b53529a34cda63d3129854bba5c52d695f4aca55529e94d
          else
            if j < 24 then
              0x530a95d492a3d51ca8c5442a1f509a7f53ee9f54f7a7ad3c69d9
            else
              0x55aaaad552a9f54caa5d526a8b542aa054fea7b53aa9bd4cea63
        else
          if j < 27 then
            if j < 26 then
              0x596aca5646b1b58aac45606af3578abb55ceae556cab3d582abd
            else
              0x5e1aee576eb9b5ccae4d71ab895bdadbd6cab5d5abad4568eb3f
          else
            if j < 28 then
              0x62fb16d882c31617b095822c0b603afed7eabe95f0af7579ebcb
            else
              0x672b38d98ecbb65cb2d5966c9d64ab245912c8363bb1cd8dac61
  else
    if j < 43 then
      if j < 36 then
        if j < 32 then
          if j < 30 then
            0x6aab53da7ed3d696b4ada42d1f689b43da06d0167db3dd9e2ceb
          else
            if j < 31 then
              0x6eab74db9adc96e3b6f5b6edab6d1b635b16d876c2b605af2d69
            else
              0x72bb92dc76e35717b89dc42e1d70bb825bfedfd6f9b79dbcaddb
        else
          if j < 34 then
            if j < 33 then
              0x76abb45d86eb975bbac5d36e95747ba1dcfae75738b9adcbae59
            else
              0x7a9bd3de9af477a1bcc5e52f2578bbc35e16f0777cbbbdddaedb
          else
            if j < 35 then
              0x7ecbf4dfa2fbb7dabecdf5afa77d1be85f2af7f7b5bd9deb6f59
            else
              0x839c1a60a303f81ec0e6057025810c07e01f0037febfedfdefe9
      else
        if j < 39 then
          if j < 37 then
            0x878c39e1930c185dc2c615f0a5851c276127091843c2160f7079
          else
            if j < 38 then
              0x8c0c5be2d31638afc56628f14589cc4b624f115885c4161fb0f3
            else
              0x906c7ee3eb1ef8f3c75e3a31c58e1c6ae34f1a58d0c66e31b183
        else
          if j < 41 then
            if j < 40 then
              0x947c9f64f3273938c97e4a7247920c8de46322b914c88e43f21d
            else
              0x996cc9e63330d983cbf65bf2d1966cb0657f2b995acace55f297
          else
            if j < 42 then
              0x9c9ce467173879c0cdee6db3699b3cd766af34f9a4cd16687337
            else
              0xa17d0868373ff9fccfce7db3eb9efcf667ab3c39ddcebe73f39d
    else
      if j < 50 then
        if j < 46 then
          if j < 44 then
            0xa5ed2de9634a1a4fd26691b475a38d1be8d7459a26d116877433
          else
            if j < 45 then
              0xaa1d506a7b537a95d4a6a4b51fa8bd446a17505a73d38e9ab4cb
            else
              0xae2d706b775b5acdd65eb2358fac1d5feafb56bab3d596abf549
        else
          if j < 48 then
            if j < 47 then
              0xb27d916c7b639b19d896c37619b0ad84ec1f609b03d7debaf5cd
            else
              0xb6cdb4ed9f6c3b5edad6d5f6a9b4fda5ed27675b37d9b6cd3655
          else
            if j < 49 then
              0xbbbdd8eebb741b99dc9ee4770fb84dbe6def6edb75db96dc36db
            else
              0xbfadfcefd37e1beadf2ef937bfbdcdecef4b79fbcdde56f1b77b
      else
        if j < 53 then
          if j < 51 then
            0xc3fe1f70ef871c33e15709b849c21e0ef06f835c0ee04f00f7ff
          else
            if j < 52 then
              0xc75e3971bf8d9c6be34718f8c1c5ce2cf15b8a7c4ee26f11f885
            else
              0xcd1e66732f993cc0e5e72b7951ca4e517267931c8de4571fb8f5
        else
          if j < 55 then
            if j < 54 then
              0xd16e88f443a17d08e8174079fdcf6e76f39f9c7cdae6c73579a9
            else
              0xd58eab7557aa7d49ea2750fa7dd3de9af4d3a51d26e8ff46ba2f
          else
            if j < 56 then
              0xd9decdf663b2fd92ec8f60baffd7debcf5c7ad7d6aeb3f593ab9
            else
              0x1b59daaed3f68fb41

def goals : List ℕ := [2,6,14,18,22,26,34,38,42,46,54,58,62]

def cores : ℕ → List ℕ
  | 14 => [11, 13]
  | 18 => [17, 77]
  | 22 => [7, 13, 19]
  | 26 => [13, 17, 23, 133]
  | 34 => [7, 11, 31, 221]
  | 38 => [7, 11, 29, 37]
  | 42 => [11, 13, 29, 41, 119, 161, 217, 437]
  | 46 => [7, 11, 19, 37, 43, 299, 377, 493]
  | 54 => [11, 17, 23, 41, 53, 91, 133, 203, 259, 301, 329, 377, 403, 481, 589]
  | 58 => [7, 19, 31, 143, 187, 221, 407, 473, 493, 517, 533, 629, 697]
  | 62 => [13, 23, 31, 49, 53, 59, 61, 77, 119, 133, 187, 203, 209, 259, 287, 301, 319, 451, 517, 697, 817]
  | _ => []

end W9061584.Search
end

section
namespace W9061584.Search

def limit : ℕ := 10^21
def primeAt (i : ℕ) : ℕ :=
  if i < primes.size then (primeLookupWord (i/16) >>> (13*(i%16))) % 8192 else 0

/-- Numerator and denominator of the upper abundancy bound for the next r primes. -/
def floorPair (i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | r+1 =>
    let z := floorPair i r
    let p := primeAt (i+r)
    (z.1*p, z.2*(p-1))

def viable (a s i m : ℕ) : Bool :=
  let h := floorPair i m
  decide (a*h.1 < limit ∧ 2*a*h.2 < s*h.1)

def covered (a δ : ℕ) : Bool :=
  (cores δ).any fun k => a % k == 0

/-- Strip all powers of p and accumulate sigma(p^e). none refuses insufficient fuel. -/
def peel (p : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | f+1, r, s => if r%p=0 then peel p f (r/p) (s*p+1) else some (r,s)

def strideProduct (j : ℕ) : ℕ :=
  (0xe78c749d7a11969510d65ae765d179166ace77a49258cc2c92aa997283d1113556490c3a9879e9b1e5cf39e2c289558a598c46c45d87137607073a9108c8aef2bac76879ce5880ea7cdd09822f8a26d41e60066f9e6b060a6e0c108efdfe9984113f6cfd77679c27cc223df10dfe436504285ba2b3fc867034ec9e3af6d6a2613e581d143aff0eba370d0311d823caaa5a7b6c07926399d2f7745847c45e3d9dc90a17ef0225b8e6ad6dbbcc9abdea617dfc264c61ab26887ef39723ace7016204284642a40673b9acdb019e72d393303b76341f91a684ff00fe0dc2adcf5623417a9d6ca73e030b0e79774ae26d6dbede1900ae701e6f867717ff669246cd1143cec419166bf50cdcfd804100746bace365a744126b376e4dc586b7be0a44ad040a9a1cf44700520da849ba0a8fe314de6afc4493be058d95814c3c302371530033cb4dfbcf8faa1587e012795256b4d273cff173eb517cdf9900205889e38b5b7c076401a5ab4f3b32e2e39904b8f3f468a3f10015e72256c343e880b5422c9f3a50fb0ba8ec35859de9f44fd3000df8cfbb41826bbdfa91daf4f98e234be9058e8205c52778a700088b832c1548af95084109b822b402a23e199873554aecfeff00055768b52a6d344502aabb63fd22315a0f1648e58ce00c632f0003425f2273eef0b6163cd7f4f106fed9eae9787a6f9cb2a0670001e775b1786d67c4e6b80048cd2f63020d4606bc575c02cacb000127ad906f3064ae8ad670411f2bd160d38ab9ad5d9dd610c50000ad0330d4c636f2e5f2b254556f679ae8158f6d439e6bb4ab0000671c42f4679721726640beb4a9bf7892e78485c9947bb10f00003a0217e7bbf8f1a74afc3628433709b0d19ba93f3593ff79000021453b528d0b4d465abc88cfa7991d1ea290f0db058fe5b100001400658c62ea1e7de18eb0365c20b59d83ea5b1bbfca052300000a7d125e09250eb58e3058a82c9d00aba6c25a5ca0a65069000005bfd99ba5a21d06d51206f25614a258ed0726d625df6817000002be712cd86756a970422135d54fbd5e6b303e1d73181db500000149790f97c13d28e32ecaace78aed63284bfb2bc5f3c9b30000009bc9145073a76c59b658377d1098419b2b73140f775afd000000525e5fe378449c6d2340024ed2549de09201722b4f61b100000029108de643c8f88839bd89cec2009a4a0e72922419c91f0000000f8817a638ef5fa703bae06d497752ab16fcb257025b0d00000007646046af9a689e738b183dabed8efdda99127374ff550000000307a6d42fb58fb7c268f2597f503ee46d6fd0a4276fb7000000012c1bcde935b44503b6bac5ee562d6022bdce6383119d000000007373a2aebc3d8f8a49459a17b83007350c4df6532dc900000000265d2889c353c2ea867cc34002855d849f568ed9485f000000000b88f53cac99cd9c1b47d6de0ac73cbd74b3638412b10000000003d4c5c7929fe1bc74c6b974c4392344a87fb3c33261000000000135c91b11dad8d198a4459034a89799f3186bfb670900000000004adc9d61b8759cd772d11059cf0d127e2f5bf610cd000000000011eadbd28c0aa64b30024b6d82889261887b60ee130000000000034bdb81c9a618e97c634cf3298c92e15d0dbd13cd000000000000addbdad4850eaac2ca264bf99ded3e1f07919ac900000000000018d9c0f87c89b6c258071aa0760b134a7883db050000000000000307f14315d45758412383e07ae6cf15b045d01d000000000000003efcd084e667c855f19eb5c6c8ea119a7b218900000000000000050b7f3ca2087c69c20ac11fbf32ef6e4e115300000000000000002b36d26a9127100a6890fc77c9925f85d953000000000000000000fb3a2e2b7a912ba638bcd1ad63e3cf6ad1000000000000000000018fff02e26261079121f13b5d127efec900000000000000000000008667de4dc3a6791d5260ea82afd88300000000000000000000000000cbadfa429cce372785e4e53da7000000000000000000000000000000000001c443f2f861d29c3a >>> (208*j)) % (2^208)

/-- All retained tables are separately certified by StrideSound.field_divides. -/
def primeStride (r i : ℕ) : ℕ :=
  if i%16=0 ∧ i+16 ≤ primes.size ∧ Nat.gcd r (strideProduct (i/16))=1 then 16 else 1

/-- zero denotes a certified exhaustion of possible small factors, none a table overflow. -/
def smallFactor (r m : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, i =>
    let p := primeAt i
    if p < 2 then none else
    if r < p^(max 3 m) then some 0 else
    if r%p=0 then some p else smallFactor r m f (i+primeStride r i)

def squarefreePairPossible (r z lo : ℕ) : Bool :=
  let b := z-r-1
  if b*b < 4*r then false else
  let D := b*b-4*r
  let q := Nat.sqrt D
  decide (q*q=D ∧ (b-q)%2=0 ∧ lo  ≤  (b-q)/2)

/-- The last cofactor is rejected solely by necessary conditions. -/
def tailReject : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | m+1, r, z, lo =>
    if r < lo^(m+1) ∨ z  ≤  r ∨ r%2=0 then true else
    if m=0 then
      let d := z-r
      let p := (z-1)/d
      if (z-1)%d ≠ 0 ∨ p<lo ∨ r<p ∨ p<2 then true else
      match peel p 74 r 1 with
      | some (rest,_) => rest != 1
      | none => false
    else if m=1 && squarefreePairPossible r z lo then false else
      match smallFactor r (m+1) (primes.size+1) 0 with
      | none => false
      | some 0 => true
      | some p =>
        if p<lo then true else
        match peel p 74 r 1 with
        | none => false
        | some (rest,gs) =>
          if z%gs ≠ 0 then true else tailReject m rest (z/gs) (p+1)

def residueScan (a s δ m lo top step : ℕ) : ℕ → ℕ → Bool
  | 0, r => decide (top < r)
  | fuel+1, r =>
    if top<r then true else
    tailReject m r ((2*a*r+δ)/s) lo &&
      residueScan a s δ m lo top step fuel (r+step)

def crtCheck (a s g m lo top modl : ℕ) (ds : List ℕ) : Bool :=
  let inv := Nat.gcdA (2*a/g) modl
  ds.all fun δ =>
    let r : ℕ := ((-((δ/g : ℕ) : ℤ)*inv) % (modl : ℤ)).toNat
    residueScan a s δ m lo top modl 18 (if r=0 then modl else r)

/-- The continuation accepts larger prefixes with one fewer prime left. -/
def powerScan (cont : ℕ → ℕ → Bool) (p next a s idx left : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, pp, gs =>
    let aa := a*pp
    let ss := s*gs
    if limit ≤ aa ∨ 2*aa ≤ ss ∨ limit ≤ aa*next^left then true else
    (!viable aa ss idx left || cont aa ss) &&
      powerScan cont p next a s idx left f (pp*p) (gs*p+1)

def primeScan (cont : ℕ → ℕ → ℕ → Bool) (a s left : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, i =>
    if primes.size < i+left+1 then false else
    if !viable a s i (left+1) then true else
    let p := primeAt i
    let q := primeAt (i+1)
    powerScan (fun aa ss => cont aa ss (i+1)) p q a s (i+1) left 74 p (p+1) &&
      primeScan cont a s left f (i+1)

/-- A returns the product of earlier prime powers, S their multiplicative divisor sum.
The remaining primes are strictly increasing, with the first at least primeAt i. -/
def verify : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | m+1, a, s, i, ds =>
    if limit ≤ a ∨ 2*a ≤ s then true else
    let g := Nat.gcd s (2*a)
    let ds := ds.filter fun δ => δ%g==0 && !covered a δ
    if ds.isEmpty then true else
    let top := (limit-1)/a
    let modl := s/g
    if m>0 && top/modl ≤ 16 then crtCheck a s g (m+1) (primeAt i) top modl ds
    else if m=0 then false
    else primeScan (fun aa ss j => verify m aa ss j ds) a s m primes.size i

def checkExponent (e : ℕ) : Bool :=
  let a := 3^e
  verify 9 a ((3*a-1)/2) 3 goals

end W9061584.Search
end

section
namespace W9061584.Tail

/-- The geometric sum appearing in the divisor sum of a prime power. -/
def geometric (p : ℤ) : ℕ → ℤ
  | 0 => 1
  | e + 1 => p * geometric p e + 1

theorem geometric_succ (p : ℤ) (e : ℕ) :
    geometric p (e+1) = p^(e+1) + geometric p e := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    change p * geometric p (e+1) + 1 = p^((e+1)+1) + (p * geometric p e + 1)
    rw [ih, pow_succ p (e+1)]
    ring

theorem geometric_mul_pred (p : ℤ) (e : ℕ) :
    (p-1) * geometric p e = p^(e+1)-1 := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    change (p-1) * (p * geometric p e + 1) = p^((e+1)+1)-1
    rw [pow_succ p (e+1)]
    linear_combination p * ih

private theorem geometric_one_le {p : ℤ} (hp : 0 ≤ p) (e : ℕ) :
    1 ≤ geometric p e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change 1 ≤ p * geometric p e + 1
    nlinarith only [mul_nonneg hp (show 0 ≤ geometric p e by omega)]

/-- Here S is the divisor sum of a prefix and D is its deficiency 2a − S. -/
theorem one_prime (S D p E : ℤ)
    (h : S*(p+1) = (D+S)*p+E) : D*p = S-E := by
  linear_combination -h

/-- If the final exponent is at least two, its prime lies in a unit-width interval. -/
theorem one_prime_power {S D p E : ℤ} (e : ℕ) (hp : 1 < p)
    (hE : 0 ≤ E) (hS : E < S)
    (h : S*geometric p (e+2) = (D+S)*p^(e+2)+E) :
    S < D*p ∧ D*(p-1) < S := by
  have powpos : 0 < p^(e+1) := pow_pos (by omega) _
  have powpos2 : 0 < p^(e+2) := pow_pos (by omega) _
  have low : D*p * p^(e+1) = S*p^(e+1) + S*geometric p e - E := by
    rw [geometric_succ p (e+1), geometric_succ p e, pow_succ p (e+1)] at h
    linear_combination -h
  have geopos := geometric_one_le (show 0 ≤ p by omega) e
  have rest : 0 < S*geometric p e - E := by
    nlinarith only [hS, mul_nonneg (show 0 ≤ S by omega) (sub_nonneg.mpr geopos)]
  have hi : (S-D*(p-1))*p^(e+2) = S + E*(p-1) := by
    have hg := geometric_mul_pred p (e+2)
    rw [pow_succ p (e+2)] at hg
    linear_combination (p-1)*h - S*hg
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith only [low,rest] : S*p^(e+1) < D*p*p^(e+1)) powpos.le
  · by_contra! bad
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) powpos2.le
    nlinarith only [hi,hnonpos,hS,hE,mul_nonneg hE (show 0 ≤ p-1 by omega)]

/-- When both remaining primes occur to the first power, a single product controls the pair. -/
theorem two_primes {a S p q E : ℤ}
    (h : S*(p+1)*(q+1) = 2*a*p*q+E) :
    ((2*a-S)*p-S)*((2*a-S)*q-S) = 2*a*S-(2*a-S)*E := by
  linear_combination -(2*a-S)*h

end W9061584.Tail
end

section
namespace W9061584.Cofactor

open W9061584.Tail

/-- Divisor sum and value determine the base of a nontrivial prime power. -/
theorem recover_base (p : ℤ) (e : ℕ) :
    p*(geometric p (e+1)-p^(e+1)) = geometric p (e+1)-1 := by
  calc p*(geometric p (e+1)-p^(e+1)) = p*geometric p e := by
         rw [geometric_succ]; ring
       _ = geometric p (e+1)-1 := by change _ = p*geometric p e+1-1; ring

/-- For two distinct first powers, the sum of the primes is σ(R)−R−1. -/
theorem squarefree_pair {p q R T : ℤ} (hr : R=p*q) (ht : T=(p+1)*(q+1)) :
    (T-R-1)^2 - 4*R = (q-p)^2 := by
  rw [hr,ht];ring

/-- With two primes and one repeated exponent, the smaller prime is at most the cube root. -/
theorem repeated_pair_cube {p q e f : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hrepeated : 2 ≤ e ∨ 2 ≤ f) :
    p^3 ≤ p^e*q^f := by
  have pe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have qf : q ≤ q^f := Nat.le_self_pow (by omega) q
  rcases hrepeated with h|h
  · calc p^3 = p^2*p := by ring
         _ ≤ p^e*q^f := Nat.mul_le_mul (by gcongr) (hpq.trans qf)
  · calc p^3 = p*p^2 := by ring
         _ ≤ p^e*q^f := Nat.mul_le_mul pe (by calc p^2 ≤ q^2 := by gcongr
                                                    _ ≤ q^f := by gcongr; omega)

/-- Any three ordered nontrivial factors force the same cube-root bound. -/
theorem triple_cube {p x y z r : ℕ} (hx : p ≤ x) (hy : p ≤ y) (hz : p ≤ z) (hr : 1 ≤ r) :
    p^3 ≤ x*y*z*r := by
  calc p^3 = p*p*p*1 := by ring
       _ ≤ x*y*z*r := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz) hr

end W9061584.Cofactor
end

section
namespace W9061584.Search

def geomTail (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => geomTail p e + p^e

theorem peel_sound {p c : ℕ} (hp : 0 < p) (hc : c % p ≠ 0) :
    ∀ (f e s r t : ℕ), peel p f (p^e*c) s = some (r,t) →
      r=c ∧ t=s*p^e + geomTail p e := by
  intro f
  induction f with
  | zero => simp [peel]
  | succ f ih =>
    intro e s r t h
    cases e with
    | zero =>
      simp [peel,hc] at h
      simp [geomTail, ← h.1, ← h.2]
    | succ e =>
      have he : p^(e+1)*c = p*(p^e*c) := by rw [pow_succ']; ac_rfl
      have hdiv : p*(p^e*c)/p = p^e*c := Nat.mul_div_cancel_left _ hp
      simp only [peel, he, Nat.mul_mod_right, if_true, hdiv] at h
      obtain ⟨hr,ht⟩ := ih e (s*p+1) r t h
      refine ⟨hr, ?_⟩
      rw [ht, geomTail, pow_succ]
      ring

theorem squarefreePair_possible {lo p q : ℕ} (hl : lo ≤ p) (hpq : p ≤ q) :
    squarefreePairPossible (p*q) ((p+1)*(q+1)) lo = true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hz : (p+1)*(p+k+1) = p*(p+k) + (p+(p+k)) + 1 := by ring
  have hb : (p+1)*(p+k+1) - p*(p+k) - 1 = p+(p+k) := by rw [hz]; omega
  have hdisc : (p+(p+k))*(p+(p+k)) = 4*(p*(p+k)) + k^2 := by ring
  unfold squarefreePairPossible
  simp only [hb,hdisc]
  have hnot : ¬(4*(p*(p+k)) + k^2 < 4*(p*(p+k))) := by omega
  have hs : Nat.sqrt (k^2) = k := Nat.sqrt_eq' k
  simp only [hnot, if_false, Nat.add_sub_cancel_left, hs]
  have hk : k*k = k^2 := by ring
  simp [hk,show p + (p+k) - k = 2*p by omega,hl]
end W9061584.Search
end

section
/-
The sorted-prime representation and its prefix lemmas below are adapted from
the merged parent reduction by zianyan233 and its credited contributors,
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R1.H3.R1`,
blob f4cf37f724d078b215294ab1ff27356ea9f2f6ab. The initialization for the
thirteen-excess case and prefix gcd condition are developed here.
-/

namespace W9061584.Sorted

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy


def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]


lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega


structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant


lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']



abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos
  rw [h.eq_mul] at hh
  exact Nat.pos_of_mul_pos_right hh

lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : m < n := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := h.prime p (by simp)
    have he := h.exp p (by simp)
    have hpos : 0 < numProd n ps := numProd_pos (fun q hq => h.prime q (by simp [hq]))
    have htwo : 2 ≤ p ^ n.factorization p * numProd n ps :=
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans (Nat.le_mul_of_pos_right _ hpos)
    calc m < m * (p ^ n.factorization p * numProd n ps) := by
           simpa using Nat.mul_lt_mul_of_pos_left (show 1 < _ by omega) (h.m_pos P)
         _ = n := h.eq_mul.symm

lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

lemma initialRest {n : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (hs : n.primeFactors.sort = 3 :: ps) :
    Rest n (3 ^ n.factorization 3) ps := by
  have hsort : (3 :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hpair := List.pairwise_cons.mp hsort
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
    exact List.mem_cons_of_mem _ hp
  refine ⟨hpair.2, fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp),
    fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem p hp)), ?_, ?_, ?_⟩
  · intro p hp
    have hq := hmem p hp
    exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      P.abundant.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  · intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors (hmem p hp)
    have h' := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hd)
    exact (hpair.1 p hp).ne h'.symm
  · have he := Nat.prod_primeFactors_pow_factorization P.abundant.pos.ne'
    rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
      List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hs] at he
    exact he



lemma sorted_three {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (h3 : 3 ∣ n) :
    ∃ ps, n.primeFactors.sort = 3 :: ps := by
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  have hmem' : 3 ∈ n.primeFactors.sort := (Finset.mem_sort (r := (· ≤ ·))).mpr hmem
  cases hs : n.primeFactors.sort with
  | nil => simp [hs] at hmem'
  | cons p ps =>
    refine ⟨ps, ?_⟩
    have hP : p ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs])
    have hp := Nat.prime_of_mem_primeFactors hP
    have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hP)
    have hlt : (p :: ps).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have hle : p ≤ 3 := by
      rw [hs] at hmem'
      rcases List.mem_cons.mp hmem' with he | hm
      · omega
      · exact ((List.pairwise_cons.mp hlt).1 3 hm).le
    obtain ⟨a, ha⟩ := hpo
    have he : p = 3 := by have := hp.two_le; omega
    simp [he]


theorem initial_state {n : ℕ} (P : Problem n) (ho : Odd n)
    (hc : n.primeFactors.card = 10) (he : 3 ≤ n.factorization 3) (h5 : ¬5 ∣ n) :
    ∃ ps : List ℕ, Rest n (3 ^ n.factorization 3) ps ∧ ps.length = 9 ∧ ∀ p ∈ ps, 7 ≤ p := by
  have h3 : 3 ∣ n := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    omega
  obtain ⟨ps,hs⟩ := sorted_three ho P.abundant.pos.ne' h3
  have rest := initialRest P ho hs
  refine ⟨ps,rest,?_,?_⟩
  · have hh := congrArg List.length hs
    simp [hc] at hh
    omega
  · intro p hp
    have hpair : (3 :: ps).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have hh := (List.pairwise_cons.mp hpair).1 p hp
    have hmem : p ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (hs ▸ List.mem_cons_of_mem 3 hp)
    have hn5 : p ≠ 5 := by intro h; apply h5; simpa [h] using Nat.dvd_of_mem_primeFactors hmem
    obtain ⟨k,hk⟩ := rest.odd p hp
    omega

theorem Rest.gcd_dvd {n m E : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hE : sigma 1 n = 2*n+E) : Nat.gcd (sigma 1 m) (2*m) ∣ E := by
  have hS : Nat.gcd (sigma 1 m) (2*m) ∣ sigma 1 n := by
    rw [h.sigma_eq]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hA : Nat.gcd (sigma 1 m) (2*m) ∣ 2*n := by
    rw [h.eq_mul, ← Nat.mul_assoc];exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [hE] at hS
  exact (Nat.dvd_add_right hA).mp hS

end W9061584.Sorted
end

section
namespace W9061584.Search

def geomSum (p e : ℕ) := p^e + geomTail p e

theorem geomSum_succ (p e : ℕ) : geomSum p (e+1) = geomSum p e * p + 1 := by
  have h : ∀ k, geomTail p k * p + 1 = geomTail p k + p^k := by
    intro k
    induction k with
    | zero => simp [geomTail]
    | succ k ih => simp only [geomTail, pow_succ]; nlinarith
  unfold geomSum
  simp only [geomTail,pow_succ]
  nlinarith [h e]

theorem geomSum_powSum (p e : ℕ) : geomSum p e = W9061584.Sorted.powSum p e := by
  induction e with
  | zero => simp [geomSum,geomTail,W9061584.Sorted.powSum]
  | succ e ih => rw [geomSum_succ, W9061584.Sorted.powSum, ih]

/-- The remaining ordered prime powers, with their product and divisor sum. -/
inductive TailFactors : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (lo : ℕ) : TailFactors lo 0 1 1
  | cons {lo p e m r z : ℕ} (hp : p.Prime) (hodd : Odd p) (hl : lo ≤ p)
      (he : 1 ≤ e) (hrs : TailFactors (p+1) m r z) :
      TailFactors lo (m+1) (p^e * r) (geomSum p e * z)

theorem TailFactors.bounds {lo m r z : ℕ} (h : TailFactors lo m r z) :
    lo^m ≤ r ∧ 0 < r ∧ Odd r ∧ r ≤ z ∧ (0 < m → r < z) := by
  induction h with
  | nil lo => simp
  | @cons lo p e m r z hp hodd hl he hrs ih =>
    obtain ⟨hb,hr,ho,hz,_⟩ := ih
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
    have hpow : lo^m ≤ (p+1)^m := Nat.pow_le_pow_left (by omega) _
    have hlow : lo^(m+1) ≤ p^e*r := by
      rw [pow_succ']
      exact Nat.mul_le_mul (hl.trans hpe) (hpow.trans hb)
    have hG : p^e < geomSum p e := by
      unfold geomSum
      have : 0 < geomTail p e := by
        cases e with
        | zero => omega
        | succ e => simp [geomTail, Nat.zero_lt_of_lt (pow_pos hp.pos e)]
      omega
    have hlt := Nat.mul_lt_mul_of_pos_right hG hr
    exact ⟨hlow,Nat.mul_pos (pow_pos hp.pos _) hr,hodd.pow.mul ho,
      (hlt.trans_le (Nat.mul_le_mul_left _ hz)).le,fun _ => hlt.trans_le (Nat.mul_le_mul_left _ hz)⟩

theorem TailFactors.small_prime_free {lo m r z u : ℕ} (h : TailFactors lo m r z)
    (hu : u.Prime) (hul : u < lo) : ¬u ∣ r := by
  induction h with
  | nil => exact hu.not_dvd_one
  | @cons lo p e m r z hp ho hl he hr ih =>
    intro hd
    rcases hu.dvd_mul.mp hd with h1|h2
    · have hup : u ∣ p := hu.dvd_of_dvd_pow h1
      have : u = p := (Nat.prime_dvd_prime_iff_eq hu hp).mp hup
      omega
    · exact ih (by omega) h2

end W9061584.Search
end

section



namespace W9061584.Search

open W9061584.Sorted

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem tailFactors_of_list {n : ℕ} (ps : List ℕ) {lo : ℕ}
    (hs : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, Nat.Prime p)
    (ho : ∀ p ∈ ps, Odd p) (hl : ∀ p ∈ ps, lo ≤ p)
    (he : ∀ p ∈ ps, 1 ≤ n.factorization p) :
    TailFactors lo ps.length (numProd n ps) (sigProd n ps) := by
  induction ps generalizing lo with
  | nil => exact TailFactors.nil lo
  | cons p ps ih =>
    have hs' := List.pairwise_cons.mp hs
    have hpp := hp p (by simp)
    have ht := ih (lo:=p+1) hs'.2
      (fun q hq => hp q (by simp [hq])) (fun q hq => ho q (by simp [hq]))
      (fun q hq => hs'.1 q hq) (fun q hq => he q (by simp [hq]))
    have hh := TailFactors.cons hpp (ho p (by simp)) (hl p (by simp)) (he p (by simp)) ht
    simpa only [numProd,sigProd,List.map_cons,List.prod_cons,List.length_cons,
      geomSum_powSum, powSum_eq_sigma hpp] using hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem Sorted.Rest.tailFactors {n a lo : ℕ} {ps : List ℕ} (h : Rest n a ps)
    (hl : ∀ p ∈ ps, lo ≤ p) : TailFactors lo ps.length (numProd n ps) (sigProd n ps) :=
  tailFactors_of_list ps h.sorted h.prime h.odd hl h.exp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem geomTail_identity (p e : ℕ) : geomTail p e * p + 1 = geomSum p e := by
  induction e with
  | zero => simp [geomSum,geomTail]
  | succ e ih =>
    rw [geomSum_succ,geomTail]
    unfold geomSum at ih ⊢
    nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem singleton_formula (r z lo : ℕ) :
    tailReject 1 r z lo =
      if r < lo^1 ∨ z ≤ r ∨ r%2=0 then true else
      let p := (z-1)/(z-r)
      if (z-1)%(z-r) ≠ 0 ∨ p<lo ∨ r<p ∨ p<2 then true else
      match peel p 74 r 1 with
      | some (rest,_) => rest != 1
      | none => false := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem tailReject_singleton {p lo e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hl : lo ≤ p) (he : 1 ≤ e) :
    tailReject 1 (p^e) (geomSum p e) lo = false := by
  have ht : TailFactors lo 1 (p^e) (geomSum p e) := by
    simpa using TailFactors.cons hp ho hl he (TailFactors.nil (p+1))
  obtain ⟨hlo,hr,hodd,_,hlt⟩ := ht.bounds
  have hlt' := hlt (by decide)
  have hne : p^e % 2 ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
  have hbad : ¬(p^e < lo^1 ∨ geomSum p e ≤ p^e ∨ p^e%2=0) := by omega
  have hd : geomSum p e - p^e = geomTail p e := by simp [geomSum]
  have hd0 : 0 < geomTail p e := by omega
  have hn : geomSum p e - 1 = p*geomTail p e := by
    have hh := geomTail_identity p e
    rw [Nat.mul_comm] at hh
    omega
  have hm : (geomSum p e - 1) % (geomSum p e - p^e) = 0 := by simp [hn,hd]
  have hq : (geomSum p e - 1) / (geomSum p e - p^e) = p := by
    rw [hn,hd,Nat.mul_div_cancel _ hd0]
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hbad2 : ¬((geomSum p e - 1) % (geomSum p e-p^e) ≠ 0 ∨ p<lo ∨ p^e<p ∨ p<2) := by
    have := hp.two_le
    omega
  rw [singleton_formula, if_neg hbad]
  dsimp only
  rw [hq, if_neg hbad2]
  cases h : peel p 74 (p^e) 1 with
  | none => rfl
  | some x =>
    obtain ⟨r,t⟩ := x
    have hh := peel_sound (c:=1) hp.pos (by simp [Nat.mod_eq_of_lt hp.one_lt]) 74 e 1 r t
    have hr' := (hh (by simpa using h)).1
    simp [hr']

end W9061584.Search
end

section
namespace W9061584.Search

/-- A bounded certificate for each position in a half-open interval. -/
def checkedSpan (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

theorem joinSpans {f : ℕ → Bool} {lo mid hi : ℕ}
    (left : checkedSpan f lo mid) (right : checkedSpan f mid hi) :
    checkedSpan f lo hi := by
  intro i hlow hhigh
  by_cases below : i < mid
  · exact left i hlow below
  · exact right i (by omega) hhigh

theorem singletonSpan {f : ℕ → Bool} {i : ℕ} (h : f i = true) :
    checkedSpan f i (i+1) := by
  intro k hl hh
  have eq : k=i := by omega
  simpa only [eq] using h

end W9061584.Search
end

section
namespace W9061584.Search

/-- Recover a table index from the existence proved by the factorial certificate. -/
def seek (q : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | f+1, i => if primeAt i = q then i else seek q f (i+1)

def locate (q : ℕ) : ℕ := seek q 901 0

theorem seek_hit {q j : ℕ} (h : primeAt j = q) (fuel i : ℕ) (hl : i ≤ j)
    (hu : j < i + fuel) : seek q fuel i < i+fuel ∧ primeAt (seek q fuel i) = q := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    by_cases he : primeAt i = q
    · rw [seek, if_pos he]
      exact ⟨by omega,he⟩
    · have ne : i ≠ j := by
        intro hij
        subst i
        exact he h
      have ht := ih (i+1) (by omega) (by omega)
      rw [seek, if_neg he]
      exact ⟨by omega,ht.2⟩

def smallPrimorial : ℕ := 267064515689275851355624017992790

set_option maxRecDepth 4096 in
private theorem small_divides : ∀ p : Fin 84, p.val.Prime → p.val ∣ smallPrimorial := by
  decide +kernel

def primeScreen (p : ℕ) : Bool :=
  if p ≤ 83 then decide p.Prime else decide (p ≤ 7001 ∧ Nat.gcd p smallPrimorial = 1)

theorem primeScreen_sound {p : ℕ} (h : primeScreen p = true) : p.Prime := by
  by_cases hs : p ≤ 83
  · simpa [primeScreen,hs] using h
  have pair : p ≤ 7001 ∧ Nat.gcd p smallPrimorial = 1 := by simpa [primeScreen,hs] using h
  by_contra bad
  have hn := Nat.minFac_sq_le_self (show 0 < p by omega) bad
  have hc : p.minFac ≤ 83 := by
    by_contra! ht
    have hbig := (Nat.pow_le_pow_left (show 84 ≤ p.minFac by omega) 2).trans hn
    norm_num at hbig
    omega
  have hprime := Nat.minFac_prime (show p ≠ 1 by omega)
  have hfac := small_divides ⟨p.minFac, by omega⟩ hprime
  have h1 : p.minFac ∣ Nat.gcd p smallPrimorial := Nat.dvd_gcd (Nat.minFac_dvd p) hfac
  rw [pair.2] at h1
  exact hprime.not_dvd_one h1

def entryOK (i : ℕ) : Bool :=
  if i < 901 then decide (primeScreen (primeAt i) = true ∧ (i+1 < 901 → primeAt i < primeAt (i+1))) else true

def tableRange (f : ℕ → Bool) (base width : ℕ) : Bool :=
  (List.range width).all fun j => f (base+j)

theorem tableRange_hit {f : ℕ → Bool} {base width j : ℕ} (h : tableRange f base width = true)
    (hj : j < width) : f (base+j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem span_of_tableRange {f : ℕ → Bool} {a w : ℕ} (h : tableRange f a w = true) :
    checkedSpan f a (a+w) := by
  intro i hl hh
  have hm := tableRange_hit (j := i-a) h (by omega)
  have eq : a+(i-a) = i := by omega
  simpa only [eq] using hm

end W9061584.Search
end

section
namespace W9061584.Search

def strideRow (k : ℕ) : Bool :=
  if k < 901 then decide (primeAt k ∣ strideProduct (k/16)) else true

private theorem strideRow0 : tableRange strideRow 0 16 = true := by decide +kernel
private theorem strideRow1 : tableRange strideRow 16 16 = true := by decide +kernel
private theorem strideRow2 : tableRange strideRow 32 16 = true := by decide +kernel
private theorem strideRow3 : tableRange strideRow 48 16 = true := by decide +kernel
private theorem strideRow4 : tableRange strideRow 64 16 = true := by decide +kernel
private theorem strideRow5 : tableRange strideRow 80 16 = true := by decide +kernel
private theorem strideRow6 : tableRange strideRow 96 16 = true := by decide +kernel
private theorem strideRow7 : tableRange strideRow 112 16 = true := by decide +kernel
private theorem strideRow8 : tableRange strideRow 128 16 = true := by decide +kernel
private theorem strideRow9 : tableRange strideRow 144 16 = true := by decide +kernel
private theorem strideRow10 : tableRange strideRow 160 16 = true := by decide +kernel
private theorem strideRow11 : tableRange strideRow 176 16 = true := by decide +kernel
private theorem strideRow12 : tableRange strideRow 192 16 = true := by decide +kernel
private theorem strideRow13 : tableRange strideRow 208 16 = true := by decide +kernel
private theorem strideRow14 : tableRange strideRow 224 16 = true := by decide +kernel
private theorem strideRow15 : tableRange strideRow 240 16 = true := by decide +kernel
private theorem strideRow16 : tableRange strideRow 256 16 = true := by decide +kernel
private theorem strideRow17 : tableRange strideRow 272 16 = true := by decide +kernel
private theorem strideRow18 : tableRange strideRow 288 16 = true := by decide +kernel
private theorem strideRow19 : tableRange strideRow 304 16 = true := by decide +kernel
private theorem strideRow20 : tableRange strideRow 320 16 = true := by decide +kernel
private theorem strideRow21 : tableRange strideRow 336 16 = true := by decide +kernel
private theorem strideRow22 : tableRange strideRow 352 16 = true := by decide +kernel
private theorem strideRow23 : tableRange strideRow 368 16 = true := by decide +kernel
private theorem strideRow24 : tableRange strideRow 384 16 = true := by decide +kernel
private theorem strideRow25 : tableRange strideRow 400 16 = true := by decide +kernel
private theorem strideRow26 : tableRange strideRow 416 16 = true := by decide +kernel
private theorem strideRow27 : tableRange strideRow 432 16 = true := by decide +kernel
private theorem strideRow28 : tableRange strideRow 448 16 = true := by decide +kernel
private theorem strideRow29 : tableRange strideRow 464 16 = true := by decide +kernel
private theorem strideRow30 : tableRange strideRow 480 16 = true := by decide +kernel
private theorem strideRow31 : tableRange strideRow 496 16 = true := by decide +kernel
private theorem strideRow32 : tableRange strideRow 512 16 = true := by decide +kernel
private theorem strideRow33 : tableRange strideRow 528 16 = true := by decide +kernel
private theorem strideRow34 : tableRange strideRow 544 16 = true := by decide +kernel
private theorem strideRow35 : tableRange strideRow 560 16 = true := by decide +kernel
private theorem strideRow36 : tableRange strideRow 576 16 = true := by decide +kernel
private theorem strideRow37 : tableRange strideRow 592 16 = true := by decide +kernel
private theorem strideRow38 : tableRange strideRow 608 16 = true := by decide +kernel
private theorem strideRow39 : tableRange strideRow 624 16 = true := by decide +kernel
private theorem strideRow40 : tableRange strideRow 640 16 = true := by decide +kernel
private theorem strideRow41 : tableRange strideRow 656 16 = true := by decide +kernel
private theorem strideRow42 : tableRange strideRow 672 16 = true := by decide +kernel
private theorem strideRow43 : tableRange strideRow 688 16 = true := by decide +kernel
private theorem strideRow44 : tableRange strideRow 704 16 = true := by decide +kernel
private theorem strideRow45 : tableRange strideRow 720 16 = true := by decide +kernel
private theorem strideRow46 : tableRange strideRow 736 16 = true := by decide +kernel
private theorem strideRow47 : tableRange strideRow 752 16 = true := by decide +kernel
private theorem strideRow48 : tableRange strideRow 768 16 = true := by decide +kernel
private theorem strideRow49 : tableRange strideRow 784 16 = true := by decide +kernel
private theorem strideRow50 : tableRange strideRow 800 16 = true := by decide +kernel
private theorem strideRow51 : tableRange strideRow 816 16 = true := by decide +kernel
private theorem strideRow52 : tableRange strideRow 832 16 = true := by decide +kernel
private theorem strideRow53 : tableRange strideRow 848 16 = true := by decide +kernel
private theorem strideRow54 : tableRange strideRow 864 16 = true := by decide +kernel
private theorem strideRow55 : tableRange strideRow 880 16 = true := by decide +kernel
private theorem strideRow56 : tableRange strideRow 896 16 = true := by decide +kernel

private theorem strideBlocks : ∀ j, j < 57 → tableRange strideRow (j*16) 16 = true
  | 0, _ => strideRow0
  | 1, _ => strideRow1
  | 2, _ => strideRow2
  | 3, _ => strideRow3
  | 4, _ => strideRow4
  | 5, _ => strideRow5
  | 6, _ => strideRow6
  | 7, _ => strideRow7
  | 8, _ => strideRow8
  | 9, _ => strideRow9
  | 10, _ => strideRow10
  | 11, _ => strideRow11
  | 12, _ => strideRow12
  | 13, _ => strideRow13
  | 14, _ => strideRow14
  | 15, _ => strideRow15
  | 16, _ => strideRow16
  | 17, _ => strideRow17
  | 18, _ => strideRow18
  | 19, _ => strideRow19
  | 20, _ => strideRow20
  | 21, _ => strideRow21
  | 22, _ => strideRow22
  | 23, _ => strideRow23
  | 24, _ => strideRow24
  | 25, _ => strideRow25
  | 26, _ => strideRow26
  | 27, _ => strideRow27
  | 28, _ => strideRow28
  | 29, _ => strideRow29
  | 30, _ => strideRow30
  | 31, _ => strideRow31
  | 32, _ => strideRow32
  | 33, _ => strideRow33
  | 34, _ => strideRow34
  | 35, _ => strideRow35
  | 36, _ => strideRow36
  | 37, _ => strideRow37
  | 38, _ => strideRow38
  | 39, _ => strideRow39
  | 40, _ => strideRow40
  | 41, _ => strideRow41
  | 42, _ => strideRow42
  | 43, _ => strideRow43
  | 44, _ => strideRow44
  | 45, _ => strideRow45
  | 46, _ => strideRow46
  | 47, _ => strideRow47
  | 48, _ => strideRow48
  | 49, _ => strideRow49
  | 50, _ => strideRow50
  | 51, _ => strideRow51
  | 52, _ => strideRow52
  | 53, _ => strideRow53
  | 54, _ => strideRow54
  | 55, _ => strideRow55
  | 56, _ => strideRow56
  | j+57, h => by omega

private theorem field_divides (k : Fin 901) : primeAt k.val ∣ strideProduct (k.val / 16) := by
  have hk := k.isLt
  have h := strideBlocks (k.val/16) (by omega)
  have hm := tableRange_hit (j := k.val%16) h (Nat.mod_lt _ (by decide))
  have he : k.val/16*16+k.val%16 = k.val := by omega
  simpa [he,strideRow,hk] using hm

/-- A skipped block has gcd one with r. Every listed prime in the block divides its
stored product, so no divisor p > 1 of r can be skipped. -/
theorem stride_before {r p i : ℕ} (hd : p ∣ r) (hp : 1 < p)
    (before : ∀ j < i, primeAt j ≠ p) (miss : r % primeAt i ≠ 0) :
    ∀ j < i+primeStride r i, primeAt j ≠ p := by
  intro j hj
  by_cases early : j < i
  · exact before j early
  by_cases good : i%16=0 ∧ i+16 ≤ primes.size ∧ Nat.gcd r (strideProduct (i/16))=1
  · have cap : j < i+16 := by simpa [primeStride,good] using hj
    have jv : j < 901 := by
      have h901 : primes.size=901 := by decide +kernel
      have bound := good.2.1
      omega
    have block : j/16=i/16 := by have h0:=good.1; omega
    intro eqp
    have hdiv := field_divides ⟨j,jv⟩
    change primeAt j ∣ strideProduct (j/16) at hdiv
    rw [eqp,block] at hdiv
    have h := Nat.dvd_gcd hd hdiv
    rw [good.2.2] at h
    exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) h)
  · have cap : j < i+1 := by simpa [primeStride,good] using hj
    have he : j=i := by omega
    subst j
    intro eqp
    exact miss (Nat.mod_eq_zero_of_dvd (eqp ▸ hd))

end W9061584.Search
end

section
namespace W9061584.Search



set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Below the true least prime, the table contains only certified primes or its end marker. -/
def PrimeBarrier (p : ℕ) : Prop :=
  ∀ i, (∀ j < i, primeAt j ≠ p) → 2 ≤ primeAt i →
    (primeAt i).Prime ∧ primeAt i ≤ p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem smallFactor_correct {r m p : ℕ} (barrier : PrimeBarrier p)
    (hd : p ∣ r) (hmin : ∀ u, u.Prime → u < p → ¬u ∣ r)
    (hcap : p^(max 3 m) ≤ r) (f i : ℕ) (before : ∀ j < i, primeAt j ≠ p) :
    ∀ v, smallFactor r m f i = some v → v = p := by
  induction f generalizing i with
  | zero => simp [smallFactor]
  | succ f ih =>
    intro v hv
    rw [smallFactor] at hv
    split at hv
    · cases hv
    rename_i hn
    have h := barrier i before (by omega)
    have hl := Nat.pow_le_pow_left h.2 (max 3 m)
    have hbound : ¬(r < (primeAt i)^(max 3 m)) := by omega
    rw [if_neg hbound] at hv
    split at hv
    · rename_i hm
      have hdiv := Nat.dvd_of_mod_eq_zero hm
      have heq : primeAt i = p := by
        by_contra ne
        exact hmin _ h.1 (by omega) hdiv
      simpa [heq] using hv.symm
    · rename_i hm
      apply ih (i+primeStride r i) _ v hv
      have hp : 1 < p := by
        have two : 2 ≤ primeAt 0 := by decide +kernel
        have hb := (barrier 0 (by omega) two).2
        omega
      exact stride_before hd hp before hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem tail_cube_or_pair {p e m r z : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 1 ≤ e) (h : TailFactors (p+1) (m+1) r z) :
    p^(max 3 (m+2)) ≤ p^e*r ∨
      (m=0 ∧ ∀ lo ≤ p, squarefreePairPossible (p^e*r) (geomSum p e*z) lo = true) := by
  by_cases hm : 1 ≤ m
  · left
    have ht : TailFactors p (m+2) (p^e*r) (geomSum p e*z) :=
      TailFactors.cons hp ho (by omega) he h
    rw [max_eq_right (by omega : 3 ≤ m+2)]
    exact ht.bounds.1
  · have hm0 : m=0 := by omega
    subst m
    cases h with
    | @cons _ q f _ y w hq hoq hpq hf hy =>
      cases hy
      simp only [Nat.mul_one]
      by_cases hed : 2 ≤ e ∨ 2 ≤ f
      · left
        exact W9061584.Cofactor.repeated_pair_cube hp.pos (by omega) he hf hed
      · have h1 : e=1 := by omega
        have h2 : f=1 := by omega
        subst e; subst f
        right
        refine ⟨trivial,?_⟩
        intro lo hlo
        simpa [geomSum,geomTail] using squarefreePair_possible (q:=q) hlo (by omega)

end W9061584.Search
end

section
namespace W9061584.Sorted

open Finset ArithmeticFunction

private theorem ratio_floor {b p : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hle : b ≤ p) (e : ℕ) :
    sigma 1 (p^e)*(b-1) ≤ p^e*b := by
  have hcross : p*(b-1) ≤ b*(p-1) := by
    zify [hb,show 1 ≤ p by omega]
    nlinarith only [show (b : ℤ) ≤ p by exact_mod_cast hle]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by have := hp.two_le; omega)
  calc
    sigma 1 (p^e)*(b-1)*(p-1) = (sigma 1 (p^e)*(p-1))*(b-1) := by ring
    _ ≤ (p^e*p)*(b-1) := Nat.mul_le_mul_right _ (sigma_prime_pow_mul_pred_lt hp e).le
    _ ≤ p^e*b*(p-1) := by simpa only [mul_assoc] using Nat.mul_le_mul_left (p^e) hcross

/-- Any certified increasing prime floor table can be used for either pruning bound. -/
theorem Rest.floor_bounds {n A : ℕ} {ps floor : List ℕ} (h : Rest n A ps)
    (hm : List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) floor ps) :
    floor.prod ≤ numProd n ps ∧
    sigProd n ps * (floor.map (fun b => b-1)).prod ≤ numProd n ps * floor.prod := by
  induction ps generalizing A floor with
  | nil =>
    cases hm
    simp [sigProd,numProd]
  | cons p ps ih =>
    cases floor with
    | nil => cases hm
    | cons b bs =>
      cases hm with
      | cons hb ht =>
        obtain ⟨hN,hS⟩ := ih h.push ht
        have hp := h.prime p (by simp)
        have he := h.exp p (by simp)
        have hv := hb.2.trans (Nat.le_self_pow (by omega : n.factorization p ≠ 0) p)
        have hx := ratio_floor hp hb.1 hb.2 (n.factorization p)
        simp only [List.prod_cons, List.map_cons, numProd, sigProd] at *
        refine ⟨Nat.mul_le_mul hv hN,?_⟩
        calc
          _ = (sigma 1 (p^(n.factorization p))*(b-1)) *
              ((ps.map fun q => sigma 1 (q^(n.factorization q))).prod * (bs.map (fun j => j-1)).prod) := by ring
          _ ≤ (p^(n.factorization p)*b) * ((ps.map fun q => q^(n.factorization q)).prod*bs.prod) :=
              Nat.mul_le_mul hx hS
          _ = _ := by ring

theorem Rest.excludes_floor {n A : ℕ} {ps floor : List ℕ} (h : Rest n A ps)
    (P : Problem n)
    (hpos : 0 < (floor.map (fun b => b-1)).prod)
    (hm : List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) floor ps)
    (cut : LIMIT ≤ A*floor.prod ∨ sigma 1 A * floor.prod ≤ 2*A*(floor.map (fun b => b-1)).prod) :
    False := by
  obtain ⟨hN,hS⟩ := h.floor_bounds hm
  rcases cut with hc|hc
  · exact (not_le_of_gt P.size) (h.eq_mul ▸ hc.trans (Nat.mul_le_mul_left A hN))
  · have hx := Nat.mul_lt_mul_of_pos_right P.abund hpos
    rw [h.sigma_eq] at hx
    nth_rw 1 [h.eq_mul] at hx
    have hy := Nat.mul_le_mul_left (sigma 1 A) hS
    have hz := Nat.mul_le_mul_right (numProd n ps) hc
    linarith only [hx,hy,hz]

end W9061584.Sorted
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

def floorPrimes (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => floorPrimes i m ++ [primeAt (i+m)]

theorem floorPair_eq (i m : ℕ) :
    floorPair i m = ((floorPrimes i m).prod,
      ((floorPrimes i m).map (fun b => b-1)).prod) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [floorPair,floorPrimes,ih]

theorem floorPrimes_cons (i m : ℕ) :
    floorPrimes i (m+1) = primeAt i :: floorPrimes (i+1) m := by
  induction m with
  | zero => simp [floorPrimes]
  | succ m ih =>
    change floorPrimes i (m+1) ++ [primeAt (i+(m+1))] =
      primeAt i :: (floorPrimes (i+1) m ++ [primeAt (i+1+m)])
    rw [ih,show i+(m+1)=i+1+m by omega]
    rfl

def window (i m : ℕ) : Prop := ∀ k < m, 2 ≤ primeAt (i+k)

theorem floorPrimes_positive {i m : ℕ} (hw : window i m) :
    0 < ((floorPrimes i m).map (fun b => b-1)).prod := by
  induction m with
  | zero => simp [floorPrimes]
  | succ m ih =>
    have hh := hw m (by omega)
    have hs := ih (fun k hk => hw k (by omega))
    simpa [floorPrimes] using Nat.mul_pos hs (show 0 < primeAt (i+m)-1 by omega)

theorem floorPrimes_mono (table : ∀ p, p.Prime → PrimeBarrier p) {ps : List ℕ}
    (sorted : ps.Pairwise (· < ·)) (prime : ∀ p ∈ ps, Nat.Prime p) {i : ℕ}
    (before : ∀ k < i, ∀ p ∈ ps, primeAt k < p) (hw : window i ps.length) :
    List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) (floorPrimes i ps.length) ps := by
  induction ps generalizing i with
  | nil => exact .nil
  | cons p ps ih =>
    have hsp := List.pairwise_cons.mp sorted
    have hbase : 2 ≤ primeAt i := by simpa using hw 0 (by simp)
    have hout := table p (prime p (by simp)) i
      (fun k hk => ne_of_lt (before k hk p (by simp))) hbase
    rw [List.length_cons,floorPrimes_cons]
    refine .cons ⟨by omega,hout.2⟩ (ih hsp.2 (fun q hq => prime q (by simp [hq])) ?_ ?_)
    · intro k hk q hq
      by_cases e : k=i
      · subst k; exact lt_of_le_of_lt hout.2 (hsp.1 q hq)
      · exact before k (by omega) q (by simp [hq])
    · intro k hk
      have := hw (k+1) (by simpa using hk)
      rwa [show i+(k+1)=i+1+k by omega] at this

theorem viable_of_rest (table : ∀ p, p.Prime → PrimeBarrier p) {n a i : ℕ}
    {ps : List ℕ} (h : Rest n a ps) (P : Problem n)
    (before : ∀ k < i, ∀ p ∈ ps, primeAt k < p) (hw : window i ps.length) :
    viable a (sigma 1 a) i ps.length = true := by
  have hf := floorPrimes_mono table h.sorted h.prime before hw
  have hx := h.excludes_floor P (floorPrimes_positive hw) hf
  unfold viable
  rw [floorPair_eq]
  apply decide_eq_true
  change a*(floorPrimes i ps.length).prod < LIMIT ∧
    2*a*((floorPrimes i ps.length).map (fun b => b-1)).prod <
      sigma 1 a*(floorPrimes i ps.length).prod
  constructor
  · by_contra! hc; exact hx (Or.inl hc)
  · by_contra! hc; exact hx (Or.inr hc)

end W9061584.Search
end

section
namespace W9061584.Search




set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem multi_formula (m r z lo : ℕ) :
    tailReject (m+2) r z lo =
      if r < lo^(m+2) ∨ z ≤ r ∨ r%2=0 then true
      else if (m+1=1 && squarefreePairPossible r z lo) then false else
        match smallFactor r (m+2) (primes.size+1) 0 with
        | none => false
        | some 0 => true
        | some p =>
          if p<lo then true else
          match peel p 74 r 1 with
          | none => false
          | some (rest,gs) =>
            if z%gs ≠ 0 then true else tailReject (m+1) rest (z/gs) (p+1) := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tailReject_sound (table : ∀ p, p.Prime → PrimeBarrier p)
    {lo m r z : ℕ} (h : TailFactors lo m r z) : tailReject m r z lo = false := by
  induction h with
  | nil lo => rfl
  | @cons lo p e m r z hp ho hl he h ih =>
    cases m with
    | zero =>
      cases h
      simpa only [Nat.mul_one] using tailReject_singleton hp ho hl he
    | succ m =>
      have full := TailFactors.cons hp ho hl he h
      obtain ⟨hb,hr,hood,_,hz⟩ := full.bounds
      change lo^(m+2) ≤ p^e*r at hb
      have hh := hz (by omega)
      have hodd : (p^e*r)%2 ≠ 0 := by obtain ⟨k,hk⟩ := hood; omega
      have houter : ¬(p^e*r < lo^(m+2) ∨ geomSum p e*z ≤ p^e*r ∨ (p^e*r)%2=0) := by omega
      rw [multi_formula,if_neg houter]
      split
      · rfl
      rename_i hskip
      have hcap : p^(max 3 (m+2)) ≤ p^e*r := by
        rcases tail_cube_or_pair hp ho he h with hc|⟨hm,hq⟩
        · exact hc
        · subst m
          simp [hq lo hl] at hskip
      have hd : p ∣ p^e*r := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have own := TailFactors.cons hp ho (le_refl p) he h
      have hsr := smallFactor_correct (table p hp) hd
        (fun u hu hu' => own.small_prime_free hu hu') hcap (primes.size+1) 0 (by omega)
      cases hs : smallFactor (p^e*r) (m+2) (primes.size+1) 0 with
      | none => rfl
      | some v =>
        have hv := hsr v hs
        subst v
        have pn := hp.ne_zero
        cases p with
        | zero => contradiction
        | succ p =>
          simp only [show ¬p+1<lo by omega,if_false]
          cases hpq : peel (p+1) 74 ((p+1)^e*r) 1 with
          | none => rfl
          | some pair =>
            obtain ⟨r',g⟩ := pair
            have hn : r%(p+1) ≠ 0 := by
              intro hz
              exact h.small_prime_free hp (by omega) (Nat.dvd_of_mod_eq_zero hz)
            obtain ⟨hr',hg⟩ := peel_sound hp.pos hn 74 e 1 r' g hpq
            have hg' : g=geomSum (p+1) e := by simpa [geomSum] using hg
            clear hg
            subst r'; subst g
            have hgpos : 0 < geomSum (p+1) e := by
              unfold geomSum
              exact Nat.add_pos_left (pow_pos hp.pos _) _
            simpa [Nat.mul_div_cancel_left _ hgpos] using ih

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

theorem power_extension_bounds {n a p k b : ℕ} {ps : List ℕ}
    (h : Rest n a (p::ps)) (P : Problem n) (hn : ps ≠ [])
    (hk : k ≤ n.factorization p) (hb : ∀ q ∈ ps, b ≤ q) :
    a*p^k < limit ∧ sigma 1 a * powSum p k < 2*(a*p^k) ∧
      a*p^k*b^ps.length < limit := by
  have hp := h.prime p (by simp)
  have hs := h.push
  have hlt := hs.m_lt P hn
  have hd : a*p^k ∣ a*p^(n.factorization p) :=
    Nat.mul_dvd_mul_left _ (pow_dvd_pow p hk)
  have hdiv := dvd_trans hd hs.m_dvd
  have hle : a*p^k ≤ a*p^(n.factorization p) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hk)
  have hpref := hle.trans_lt hlt
  have hdef := sigma_deficient P.primitive hdiv hpref
  rw [h.sigma_mul_head k] at hdef
  have htail := tailFactors_of_list ps hs.sorted hs.prime hs.odd hb hs.exp
  have hfloor := htail.bounds.1
  have ht : a*p^k*b^ps.length ≤ n := by
    rw [hs.eq_mul]
    exact Nat.mul_le_mul hle hfloor
  exact ⟨hpref.trans P.size,hdef,lt_of_le_of_lt ht P.size⟩

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

/-- The complementary proper divisors sum to n after deleting a subset of excess weight. -/
theorem pseudo_of_subset {n : ℕ} {D : Finset ℕ} (P : Problem n) (hd : D ⊆ n.properDivisors)
    (hs : ∑ d ∈ D, d = sigma 1 n - 2*n) : n.Pseudoperfect := by
  refine ⟨P.abundant.pos, n.properDivisors \ D, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f:=fun d : ℕ => d) hd
  have htotal := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=n)
  have ha := Nat.abundant_iff_sum_divisors.mp P.abundant
  rw [sigma_one_apply] at hs
  omega

theorem cofactor_quantities {n a δ : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n a ps)
    (hδ : sigma 1 n = 2*n + δ) :
    0 < sigma 1 a ∧ 0 < numProd n ps ∧ numProd n ps ≤ (limit-1)/a ∧
    sigma 1 a * sigProd n ps = (2*a)*numProd n ps + δ ∧
      (2*a*numProd n ps+δ)/(sigma 1 a) = sigProd n ps := by
  have ha := h.m_pos P
  have hr := numProd_pos (n:=n) h.prime
  have hs : 0 < sigma 1 a := by
    have hab := P.abund
    rw [h.sigma_eq] at hab
    by_contra! hz
    have hz0 : sigma 1 a = 0 := by omega
    rw [hz0,Nat.zero_mul] at hab
    omega
  have htime := P.size
  change n < limit at htime
  have htop : numProd n ps ≤ (limit-1)/a := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm,←h.eq_mul]
    omega
  have heq : sigma 1 a*sigProd n ps = (2*a)*numProd n ps+δ := by
    rw [←h.sigma_eq, mul_assoc,←h.eq_mul,hδ]
  refine ⟨hs,hr,htop,heq,?_⟩
  rw [←heq,Nat.mul_div_cancel_left _ hs]

theorem root_exponent_bound {n : ℕ} (P : Problem n) :
    n.factorization 3 ≤ 44 := by
  have hd := Nat.ordProj_dvd n 3
  change 3^(n.factorization 3) ∣ n at hd
  have hle := Nat.le_of_dvd P.abundant.pos hd
  by_contra! hs
  have hpow : 3^45 ≤ 3^(n.factorization 3) :=
    Nat.pow_le_pow_right (by decide) hs
  have hfixed : LIMIT ≤ 3^45 := by decide +kernel
  exact (not_le_of_gt P.size) (hfixed.trans (hpow.trans hle))

end W9061584.Search
end

section
namespace W9061584.Search

/-- Explicit proper-divisor sets used by the small arithmetic filter. -/
def witnessRows : ℕ → List (ℕ × Finset ℕ)
  | 14 => [(11, {3, 11}), (13, {1, 13})]
  | 18 => [(17, {1, 17}), (77, {7, 11})]
  | 22 => [(7, {1, 21}), (13, {9, 13}), (19, {3, 19})]
  | 26 => [(13, {1, 3, 9, 13}), (17, {9, 17}), (23, {3, 23}), (133, {7, 19})]
  | 34 => [(7, {7, 27}), (11, {1, 33}), (31, {3, 31}), (221, {1, 3, 13, 17})]
  | 38 => [(7, {1, 3, 7, 27}), (11, {11, 27}), (29, {9, 29}), (37, {1, 37})]
  | 42 => [(11, {9, 33}), (13, {3, 39}), (29, {1, 3, 9, 29}), (41, {1, 41}), (119, {1, 3, 17, 21}), (161, {3, 7, 9, 23}), (217, {1, 3, 7, 31}), (437, {19, 23})]
  | 46 => [(7, {3, 7, 9, 27}), (11, {1, 3, 9, 33}), (19, {19, 27}), (37, {9, 37}), (43, {3, 43}), (299, {1, 9, 13, 23}), (377, {1, 3, 13, 29}), (493, {17, 29})]
  | 54 => [(11, {1, 9, 11, 33}), (17, {3, 51}), (23, {1, 3, 23, 27}), (41, {1, 3, 9, 41}), (53, {1, 53}), (91, {1, 3, 7, 9, 13, 21}), (133, {1, 7, 19, 27}), (203, {1, 3, 21, 29}), (259, {1, 7, 9, 37}), (301, {1, 3, 7, 43}), (329, {7, 47}), (377, {3, 9, 13, 29}), (403, {1, 9, 13, 31}), (481, {1, 3, 13, 37}), (589, {1, 3, 19, 31})]
  | 58 => [(7, {1, 9, 21, 27}), (19, {1, 57}), (31, {27, 31}), (143, {1, 11, 13, 33}), (187, {3, 11, 17, 27}), (221, {1, 13, 17, 27}), (407, {1, 9, 11, 37}), (473, {1, 3, 11, 43}), (493, {3, 9, 17, 29}), (517, {11, 47}), (533, {1, 3, 13, 41}), (629, {1, 3, 17, 37}), (697, {17, 41})]
  | 62 => [(13, {1, 9, 13, 39}), (23, {3, 9, 23, 27}), (31, {1, 3, 27, 31}), (49, {1, 3, 9, 49}), (53, {9, 53}), (59, {3, 59}), (61, {1, 61}), (77, {1, 7, 21, 33}), (119, {1, 3, 7, 51}), (133, {7, 9, 19, 27}), (187, {11, 51}), (203, {3, 9, 21, 29}), (209, {1, 9, 19, 33}), (259, {1, 3, 21, 37}), (287, {21, 41}), (301, {3, 7, 9, 43}), (319, {29, 33}), (451, {1, 9, 11, 41}), (517, {1, 3, 11, 47}), (697, {1, 3, 17, 41}), (817, {19, 43})]
  | _ => []

def rowOK (δ : ℕ) (r : ℕ × Finset ℕ) : Bool :=
  decide ((∑ d ∈ r.2, d) = δ ∧ ∀ d ∈ r.2, d ∣ Nat.lcm 27 r.1 ∧ d ≤ 62)

theorem cores_from_rows {δ : ℕ} (hδ : δ ∈ goals) :
    cores δ = (witnessRows δ).map Prod.fst := by
  simp only [goals, List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem witness_rows_valid {δ : ℕ} (hδ : δ ∈ goals) :
    (witnessRows δ).all (rowOK δ) = true := by
  simp only [goals, List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem covered_subset {n A δ : ℕ} (hδ : δ ∈ goals) (hn : 62 < n) (h27 : 27 ∣ n)
    (hA : A ∣ n) (h : covered A δ = true) :
    ∃ D ⊆ n.properDivisors, (∑ d ∈ D, d) = δ := by
  unfold covered at h
  obtain ⟨k,hk,hm⟩ := List.any_eq_true.mp h
  have hkn : k ∣ n := (Nat.dvd_of_mod_eq_zero (eq_of_beq hm)).trans hA
  rw [cores_from_rows hδ] at hk
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hk
  have hdiv : Nat.lcm 27 r.1 ∣ n := Nat.lcm_dvd h27 (by simpa only [he] using hkn)
  have hv := List.all_eq_true.mp (witness_rows_valid hδ) r hr
  change decide ((∑ d ∈ r.2, d) = δ ∧ ∀ d ∈ r.2, d ∣ Nat.lcm 27 r.1 ∧ d ≤ 62) = true at hv
  obtain ⟨hs,hd⟩ := of_decide_eq_true hv
  refine ⟨r.2, ?_, hs⟩
  intro d h
  obtain ⟨h₁,h₂⟩ := hd d h
  exact Nat.mem_properDivisors.mpr ⟨h₁.trans hdiv, h₂.trans_lt hn⟩

end W9061584.Search
end

section
namespace W9061584.Search

/-- Every candidate in the exact cofactor progression is reached, for arbitrary fuel.
At zero fuel the checker returns true only after exceeding top. -/
theorem residueScan_hit {a s δ m lo top step R : ℕ} (hTop : R ≤ top)
    (hT : tailReject m R ((2*a*R+δ)/s) lo = false)
    (fuel r k : ℕ) (he : R = r+step*k) :
    residueScan a s δ m lo top step fuel r = false := by
  induction fuel generalizing r k with
  | zero =>
    have hr : r ≤ R := by rw [he]; omega
    simp [residueScan, show ¬top<r by omega]
  | succ f ih =>
    have hr : r ≤ R := by rw [he]; omega
    have hb : ¬ top<r := by omega
    cases k with
    | zero =>
      have hEq : R = r := by simpa using he
      subst r
      simp [residueScan, hb, hT]
    | succ k =>
      have hEq : R = (r+step)+step*k := by rw [he, Nat.mul_succ]; omega
      simp [residueScan, hb, ih (r+step) k hEq]

theorem congruence_start (R M : ℕ) (hr : 0<R) :
    ∃ k, R = (if R%M=0 then M else R%M) + M*k := by
  have h := (Nat.mod_add_div R M).symm
  by_cases hz : R%M=0
  · cases he : R/M with
    | zero => simp [hz,he] at h; omega
    | succ j =>
      refine ⟨j, ?_⟩
      simpa [hz, he, Nat.mul_succ, Nat.add_comm] using h
  · exact ⟨R/M, by simpa [hz] using h⟩

/-- The reduced cofactor residue computed by crtCheck, in its exact executable form. -/
theorem cofactor_mod {x S T R δ g : ℕ} (hS : 0<S) (hg : g=Nat.gcd S x)
    (hδ : g ∣ δ) (he : S*T = x*R+δ) :
    R % (S/g) =
      ((-((δ/g : ℕ) : ℤ) * Nat.gcdA (x/g) (S/g)) % ((S/g : ℕ) : ℤ)).toNat := by
  let a := x/g
  let m := S/g
  let e := δ/g
  have gdS : g ∣ S := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have gdX : g ∣ x := by rw [hg]; exact Nat.gcd_dvd_right _ _
  have gpos : 0<g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hS
  have hm : g*m=S := by simpa [m, Nat.mul_comm] using Nat.div_mul_cancel gdS
  have ha : g*a=x := by simpa [a, Nat.mul_comm] using Nat.div_mul_cancel gdX
  have hge : g*e=δ := by simpa [e, Nat.mul_comm] using Nat.div_mul_cancel hδ
  have hc : Nat.gcd a m=1 := by
    change Nat.gcd (x/g) (S/g)=1
    rw [Nat.gcd_div gdX gdS, Nat.gcd_comm x S, ← hg, Nat.div_self gpos]
  have core : m*T = a*R+e := by
    apply Nat.eq_of_mul_eq_mul_left gpos
    calc g*(m*T) = (g*m)*T := by ring
         _ = S*T := by rw [hm]
         _ = x*R+δ := he
         _ = g*(a*R+e) := by rw [←ha,←hge]; ring
  have coreZ : (m:ℤ)*(T:ℤ)=(a:ℤ)*(R:ℤ)+(e:ℤ) := by exact_mod_cast core
  let u := Nat.gcdA a m
  let v := Nat.gcdB a m
  have bez : (a:ℤ)*u+(m:ℤ)*v=1 := by
    have b := Nat.gcd_eq_gcd_ab (x:=a) (y:=m)
    rw [hc] at b
    exact b.symm
  have eq : (R:ℤ) = -(e:ℤ)*u+(m:ℤ)*(u*(T:ℤ)+v*(R:ℤ)) := by
    calc (R:ℤ) = ((a:ℤ)*u+(m:ℤ)*v)*(R:ℤ) := by rw [bez]; ring
         _ = -(e:ℤ)*u+u*((a:ℤ)*(R:ℤ)+(e:ℤ))+(m:ℤ)*v*(R:ℤ) := by ring
         _ = _ := by rw [←coreZ]; ring
  have xr : ((R%m : ℕ) : ℤ) = (R:ℤ)%(m:ℤ) := by norm_cast
  change R%m = ((-(e:ℤ)*u)%(m:ℤ)).toNat
  have hr : (R:ℤ)%(m:ℤ) = (-(e:ℤ)*u)%(m:ℤ) := by
    conv_lhs => rw [eq]
    simp [Int.add_emod]
  calc R%m = (((R%m:ℕ):ℤ)).toNat := rfl
       _ = ((R:ℤ)%(m:ℤ)).toNat := congrArg Int.toNat xr
       _ = _ := congrArg Int.toNat hr

theorem crtCheck_hit {a s δ g m lo top R : ℕ} (ds : List ℕ) (hδ : δ∈ds)
    (hs : 0<s) (hg : g=Nat.gcd s (2*a)) (hdiv : g∣δ)
    (hr : 0<R) (htop : R≤top) {T : ℕ} (hsigma : s*T=(2*a)*R+δ)
    (hT : tailReject m R ((2*a*R+δ)/s) lo = false) :
    crtCheck a s g m lo top (s/g) ds = false := by
  cases hcheck : crtCheck a s g m lo top (s/g) ds with
  | false => rfl
  | true =>
    unfold crtCheck at hcheck
    have hmem := List.all_eq_true.mp hcheck δ hδ
    rw [← cofactor_mod hs hg hdiv hsigma] at hmem
    obtain ⟨k,hk⟩ := congruence_start R (s/g) hr
    have hfalse := residueScan_hit htop hT 18 _ k hk
    exact False.elim (by simp [hfalse] at hmem)

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction



set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def EveryBranch : Prop :=
  ∀ {n a i p : ℕ} {ps : List ℕ} (cont : ℕ → ℕ → ℕ → Bool),
    Problem n → Rest n a (p::ps) → ps ≠ [] →
    (∀ k < i, ∀ q ∈ p::ps, primeAt k < q) →
    primeScan cont a (sigma 1 a) ps.length primes.size i = true →
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem verify_sound (table : ∀ p, p.Prime → PrimeBarrier p) (branch : EveryBranch)
    {n δ a i : ℕ} {ps ds : List ℕ} (P : Problem n)
    (hδ : sigma 1 n = 2*n+δ) (global : δ ∈ goals) (large : 62 < n) (hd27 : 27 ∣ n)
    (h : Rest n a ps) (before : ∀ k < i, ∀ q ∈ ps, primeAt k < q) (mem : δ ∈ ds)
    (accept : verify ps.length a (sigma 1 a) i ds = true) : n.Pseudoperfect := by
  induction ps generalizing a i ds with
  | nil => simp [verify] at accept
  | cons p ps ih =>
    have hdef := h.deficient P (by simp)
    have hlt := (h.m_lt P (by simp)).trans P.size
    have hguard : ¬(limit ≤ a ∨ 2*a ≤ sigma 1 a) := by
      change a < limit at hlt
      omega
    rw [List.length_cons,verify,if_neg hguard] at accept
    let g := Nat.gcd (sigma 1 a) (2*a)
    let ds' := ds.filter (fun e => e%g==0 && !covered a e)
    have hdg : g ∣ δ := h.gcd_dvd hδ
    by_cases hcov : covered a δ = true
    · obtain ⟨D,hD,hw⟩ := covered_subset global large hd27 h.m_dvd hcov
      apply pseudo_of_subset P hD
      omega
    have hmem : δ ∈ ds' := by simp [ds',mem,Nat.mod_eq_zero_of_dvd hdg,hcov]
    have hnempty : ds'.isEmpty = false := by
      cases hds : ds' with
      | nil => simp [hds] at hmem
      | cons => rfl
    change (if ds'.isEmpty then true else _) = true at accept
    rw [hnempty] at accept
    simp only [Bool.false_eq_true,if_false] at accept
    split at accept
    · have hlow (q : ℕ) (hq : q ∈ p::ps) : primeAt i ≤ q := by
        have hp := h.prime q hq
        by_cases hi : 2 ≤ primeAt i
        · exact (table q hp i (fun j hj => ne_of_lt (before j hj q hq)) hi).2
        · have := hp.two_le; omega
      have tail := tailFactors_of_list (p::ps) h.sorted h.prime h.odd hlow h.exp
      obtain ⟨hs,hr,ht,hsig,hdiv⟩ := cofactor_quantities P h hδ
      have htail := tailReject_sound table tail
      rw [←hdiv] at htail
      have hc := crtCheck_hit ds' hmem hs (rfl : g = Nat.gcd (sigma 1 a) (2*a))
        hdg hr ht hsig htail
      simp only [List.length_cons] at hc
      rw [hc] at accept
      contradiction
    · split at accept
      · contradiction
      rename_i hn
      have hn' : ps ≠ [] := by intro e; subst ps; simp at hn
      obtain ⟨j,hj,hnext⟩ := branch _ P h hn' before accept
      exact ih h.push hj hmem hnext

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

theorem sigma_three (e : ℕ) : sigma 1 (3^e) = (3*3^e-1)/2 := by
  have h := sigma_prime_pow_mul_pred_add_one Nat.prime_three e
  rw [pow_succ] at h
  norm_num at h
  omega

theorem initial_before {ps : List ℕ} (hl : ∀ q ∈ ps, 7 ≤ q) :
    ∀ k < 3, ∀ q ∈ ps, primeAt k < q := by
  intro k hk q hq
  have hq' := hl q hq
  interval_cases k <;> exact lt_of_lt_of_le (by decide +kernel) hq'

theorem canonical_case (table : ∀ p, p.Prime → PrimeBarrier p) (branch : EveryBranch)
    (checked : ∀ e, 3 ≤ e → e ≤ 44 → checkExponent e = true)
    {n : ℕ} (P : Problem n) (odd : Odd n) (hc : n.primeFactors.card=10)
    (he : 3 ≤ n.factorization 3) (h5 : ¬5 ∣ n) (hm : sigma 1 n - 2*n ∈ goals) :
    n.Pseudoperfect := by
  obtain ⟨ps,h,hlen,hl⟩ := initial_state P odd hc he h5
  have ht := tailFactors_of_list ps h.sorted h.prime h.odd hl h.exp
  have hr := ht.bounds.1
  rw [hlen] at hr
  have hag : 62 < numProd n ps := lt_of_lt_of_le (by decide : 62 < 7^9) hr
  have hone : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have hlarge : 62 < n := by
    rw [h.eq_mul]
    exact hag.trans_le (by simpa using Nat.mul_le_mul_right (numProd n ps) hone)
  have h27 : 27 ∣ n := (pow_dvd_pow 3 he).trans (Nat.ordProj_dvd n 3)
  have hs : sigma 1 n = 2*n+(sigma 1 n-2*n) := by have := P.abund; omega
  have ok := checked (n.factorization 3) he (root_exponent_bound P)
  apply verify_sound table branch P hs hm hlarge h27 h (initial_before hl) hm
  rw [hlen,sigma_three]
  exact ok

end W9061584.Search
end

section
namespace W9061584.Search

/-- When every earlier prime floor can still contain a model, an accepted scan
has checked the entire power loop for the actual prime index. -/
theorem primeScan_visit (cont : ℕ → ℕ → ℕ → Bool) (a s left target : ℕ)
    (fuel i : ℕ) (hit : i ≤ target)
    (floors : ∀ j, i ≤ j → j ≤ target → viable a s j (left+1) = true)
    (accept : primeScan cont a s left fuel i = true) :
    powerScan (fun aa ss => cont aa ss (target+1)) (primeAt target) (primeAt (target+1))
      a s (target+1) left 74 (primeAt target) (primeAt target+1) = true := by
  induction fuel generalizing i with
  | zero => simp [primeScan] at accept
  | succ f ih =>
    by_cases bad : primes.size < i+left+1
    · simp [primeScan, bad] at accept
    have both :
        powerScan (fun aa ss => cont aa ss (i+1)) (primeAt i) (primeAt (i+1))
          a s (i+1) left 74 (primeAt i) (primeAt i+1) = true ∧
        primeScan cont a s left f (i+1) = true := by
      simpa [primeScan, bad, floors i (le_refl _) hit] using accept
    by_cases he : i=target
    · subst target
      exact both.1
    exact ih (i+1) (by omega) (fun j hj hx => floors j (by omega) hx) both.2

/-- A concrete exponent furnished by an actual factorization is checked if
its earlier partial prime powers cannot cross a valid terminating bound. -/
theorem powerScan_visit (cont : ℕ → ℕ → Bool) (p next a s idx left last : ℕ)
    (P G : ℕ → ℕ) (growP : ∀ j, P (j+1)=P j*p) (growG : ∀ j, G (j+1)=G j*p+1)
    (final : viable (a*P last) (s*G last) idx left = true)
    (fuel start : ℕ) (hstart : start ≤ last)
    (fits : ∀ j, start ≤ j → j ≤ last →
      a*P j < limit ∧ s*G j < 2*(a*P j) ∧ a*P j*next^left < limit)
    (accept : powerScan cont p next a s idx left fuel (P start) (G start) = true) :
    cont (a*P last) (s*G last) = true := by
  induction fuel generalizing start with
  | zero => simp [powerScan] at accept
  | succ f ih =>
    obtain ⟨hl,hs,ht⟩ := fits start (le_refl _) hstart
    have noStop : ¬(limit ≤ a*P start ∨ 2*(a*P start) ≤ s*G start ∨
      limit ≤ a*P start*next^left) := by omega
    have both :
        (!viable (a*P start) (s*G start) idx left || cont (a*P start) (s*G start)) = true ∧
        powerScan cont p next a s idx left f (P start*p) (G start*p+1) = true := by
      simpa [powerScan, noStop] using accept
    by_cases he : start=last
    · subst start
      simpa [final] using both.1
    have nextAccept : powerScan cont p next a s idx left f (P (start+1)) (G (start+1)) = true := by
      simpa only [growP, growG] using both.2
    exact ih (start+1) (by omega) (fun j hj hx => fits j (by omega) hx) nextAccept

end W9061584.Search
end

section
namespace W9061584.Search


set_option maxRecDepth 16384 in
private theorem prime0 : tableRange entryOK 0 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime1 : tableRange entryOK 16 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime2 : tableRange entryOK 32 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime3 : tableRange entryOK 48 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime4 : tableRange entryOK 64 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime5 : tableRange entryOK 80 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime6 : tableRange entryOK 96 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime7 : tableRange entryOK 112 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime8 : tableRange entryOK 128 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime9 : tableRange entryOK 144 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime10 : tableRange entryOK 160 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime11 : tableRange entryOK 176 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime12 : tableRange entryOK 192 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime13 : tableRange entryOK 208 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime14 : tableRange entryOK 224 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime15 : tableRange entryOK 240 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime16 : tableRange entryOK 256 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime17 : tableRange entryOK 272 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime18 : tableRange entryOK 288 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime19 : tableRange entryOK 304 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime20 : tableRange entryOK 320 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime21 : tableRange entryOK 336 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime22 : tableRange entryOK 352 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime23 : tableRange entryOK 368 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime24 : tableRange entryOK 384 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime25 : tableRange entryOK 400 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime26 : tableRange entryOK 416 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime27 : tableRange entryOK 432 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime28 : tableRange entryOK 448 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime29 : tableRange entryOK 464 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime30 : tableRange entryOK 480 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime31 : tableRange entryOK 496 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime32 : tableRange entryOK 512 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime33 : tableRange entryOK 528 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime34 : tableRange entryOK 544 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime35 : tableRange entryOK 560 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime36 : tableRange entryOK 576 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime37 : tableRange entryOK 592 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime38 : tableRange entryOK 608 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime39 : tableRange entryOK 624 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime40 : tableRange entryOK 640 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime41 : tableRange entryOK 656 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime42 : tableRange entryOK 672 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime43 : tableRange entryOK 688 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime44 : tableRange entryOK 704 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime45 : tableRange entryOK 720 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime46 : tableRange entryOK 736 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime47 : tableRange entryOK 752 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime48 : tableRange entryOK 768 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime49 : tableRange entryOK 784 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime50 : tableRange entryOK 800 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime51 : tableRange entryOK 816 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime52 : tableRange entryOK 832 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime53 : tableRange entryOK 848 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime54 : tableRange entryOK 864 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime55 : tableRange entryOK 880 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime56 : tableRange entryOK 896 16 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem prime_span : checkedSpan entryOK 0 912 :=
  joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (span_of_tableRange prime0) (joinSpans (span_of_tableRange prime1) (span_of_tableRange prime2))) (joinSpans (joinSpans (span_of_tableRange prime3) (span_of_tableRange prime4)) (joinSpans (span_of_tableRange prime5) (span_of_tableRange prime6)))) (joinSpans (joinSpans (span_of_tableRange prime7) (joinSpans (span_of_tableRange prime8) (span_of_tableRange prime9))) (joinSpans (joinSpans (span_of_tableRange prime10) (span_of_tableRange prime11)) (joinSpans (span_of_tableRange prime12) (span_of_tableRange prime13))))) (joinSpans (joinSpans (joinSpans (span_of_tableRange prime14) (joinSpans (span_of_tableRange prime15) (span_of_tableRange prime16))) (joinSpans (joinSpans (span_of_tableRange prime17) (span_of_tableRange prime18)) (joinSpans (span_of_tableRange prime19) (span_of_tableRange prime20)))) (joinSpans (joinSpans (span_of_tableRange prime21) (joinSpans (span_of_tableRange prime22) (span_of_tableRange prime23))) (joinSpans (joinSpans (span_of_tableRange prime24) (span_of_tableRange prime25)) (joinSpans (span_of_tableRange prime26) (span_of_tableRange prime27)))))) (joinSpans (joinSpans (joinSpans (joinSpans (span_of_tableRange prime28) (joinSpans (span_of_tableRange prime29) (span_of_tableRange prime30))) (joinSpans (joinSpans (span_of_tableRange prime31) (span_of_tableRange prime32)) (joinSpans (span_of_tableRange prime33) (span_of_tableRange prime34)))) (joinSpans (joinSpans (span_of_tableRange prime35) (joinSpans (span_of_tableRange prime36) (span_of_tableRange prime37))) (joinSpans (joinSpans (span_of_tableRange prime38) (span_of_tableRange prime39)) (joinSpans (span_of_tableRange prime40) (span_of_tableRange prime41))))) (joinSpans (joinSpans (joinSpans (span_of_tableRange prime42) (joinSpans (span_of_tableRange prime43) (span_of_tableRange prime44))) (joinSpans (joinSpans (span_of_tableRange prime45) (span_of_tableRange prime46)) (joinSpans (span_of_tableRange prime47) (span_of_tableRange prime48)))) (joinSpans (joinSpans (joinSpans (span_of_tableRange prime49) (span_of_tableRange prime50)) (joinSpans (span_of_tableRange prime51) (span_of_tableRange prime52))) (joinSpans (joinSpans (span_of_tableRange prime53) (span_of_tableRange prime54)) (joinSpans (span_of_tableRange prime55) (span_of_tableRange prime56))))))

set_option maxRecDepth 16384 in
theorem prime_valid {i : ℕ} (hi : i ≤ 900) : entryOK i = true :=
  prime_span i (Nat.zero_le _) (by omega)

end W9061584.Search
end

section
namespace W84Factorial

private theorem append (lo a b : Nat) :
    lo.ascFactorial a * (lo + a).ascFactorial b = lo.ascFactorial (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      lo.ascFactorial a * (lo + a).ascFactorial (b + 1) =
          (lo + a + b) * (lo.ascFactorial a * (lo + a).ascFactorial b) := by
            rw [Nat.ascFactorial_succ]
            ac_rfl
      _ = lo.ascFactorial (a + (b + 1)) := by
            rw [ih, Nat.add_succ, Nat.ascFactorial_succ, Nat.add_assoc]

def interval : Nat → Nat → Nat → Nat
  | 0, lo, count => lo.ascFactorial count
  | depth + 1, lo, count =>
      let m := count / 2
      interval depth lo m * interval depth (lo + m) (count - m)

theorem interval_eq (depth lo count : Nat) :
    interval depth lo count = lo.ascFactorial count := by
  induction depth generalizing lo count with
  | zero => rfl
  | succ depth ih =>
    simp only [interval, ih, append]
    exact congrArg (Nat.ascFactorial lo) (by omega)

theorem full : interval 9 1 7001 = Nat.factorial 7001 := by
  rw [interval_eq, Nat.one_ascFactorial]

end W84Factorial
end

section
namespace W9061584.Search

/-- Untrusted exponents. Their only required property is the exact product identity below. -/
def factorialExponent (i : ℕ) : ℕ :=
  (0x10008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000a005002801400a005002801400a005002801400a005002801400a005002801400a005002801400a005002801400a005003001800c006003001800c006003001800c006003001800c006003001800c006003001800c006003801c00e007003801c00e007003801c00e007003801c00e007003801c01000800400200100080040020010008004002001000900480240120090048024012009004802401200a005002801400a005002801400a005002c01600b005802c01600b005802c01800c006003001800c006003401a00d006803801c00e007003801e00f007803c01e00f008004002001000880440220110090048024013009804c02801400a005402c01600b005802e01800c006403201a00d006c03601d00e807803c01e00f8084046023012009004c02701400a405402c01700b806403301a80dc07a040020810c08a04802701540b206003181a40e6078043025c14a0ae06103a01f213d0c206d048c2ba2461b55b51b51 >>> (13*i)) % 8192

/-- Compute a power in blocks so every concrete exponent in the table is small. -/
private def tablePow (b e : ℕ) : ℕ :=
  (b ^ 128) ^ (e / 128) * b ^ (e % 128)

private theorem tablePow_eq (b e : ℕ) : tablePow b e = b ^ e := by
  rw [tablePow, ← pow_mul, ← pow_add, Nat.div_add_mod]

def factorLeaf (start : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => factorLeaf start k * tablePow (primeAt (start+k)) (factorialExponent (start+k))

def factorialTree : ℕ → ℕ → ℕ → ℕ
  | 0, lo, n => factorLeaf lo n
  | d+1, lo, n =>
    let m := n/2
    factorialTree d lo m * factorialTree d (lo+m) (n-m)

private def lhs1 : ℕ := 0x247c7137b1323f6dcb730d6fe383e223ff43be19d311c7d2777e95c96aaf3e36e507e08f2ce474844461f288d6c435a83eea42e097b4436b2105a856100000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1_eq : W84Factorial.interval 3 1 109 = lhs1 := by decide +kernel

private def lhs110 : ℕ := 0x7e0b3165d3a638269a9bfa0e2cf1b8ae631f700d7226721b0fd33224a8d3c0ddff3a8cb53f1d91f02a0044b30f264d3f16887db7e63213327874769eb7e308b56cab060336307d273d65dd457f0a6a408b366ca6855a2000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs110_eq : W84Factorial.interval 3 110 109 = lhs110 := by decide +kernel

private def lhs219 : ℕ := 0x2134b4f6c42d32c4a77c91a62bc9d06a13eb5a37c14229cf506982be36255e36b446f4053dec4e41f39ce7ec028b1defe87755fe7d21d7333528abafd7855bbdc83725c75e22b08ab09a9ae4497096d5293b0e7c43d926cd421a3fc48dd57cec0e000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs219_eq : W84Factorial.interval 3 219 109 = lhs219 := by decide +kernel

private def lhs328 : ℕ := 0x90755b2f9b48670b31b72834d7a320216da51d818604941891543a85917ad0d7e3075b9097478a885e97234c30af69cc3e0d83deab7bd501492d5054ac2fd30358a2409f33b157858e1055262b8447ec2156c2025c0782887084a8478a40d843795b9a220da52d732000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs328_eq : W84Factorial.interval 3 328 110 = lhs328 := by decide +kernel

private def lhs438 : ℕ := 0x551d1e65b25d640d7afba6806148c227790ca3f1eeffe5f3049643df335ae774cd88c4afcd7b55e68d7bbfb51c2daaf0bbb530504e24a6ee97c4c2c63f7b2daf8e8c905d580a1fe703eec3b85b4013466bd410f22f43cca5e8e09e134881a4bac1331590c359ef60c7e85de70000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs438_eq : W84Factorial.interval 3 438 109 = lhs438 := by decide +kernel

private def lhs547 : ℕ := 0xa28968212c0adbdb702432ff7f80e8386b03aa29328e57d9e6288550229dc81737cb3f871779219291aecff4279036a6fb6eb5c5ff132a0c3384598a1ae8941e1be4728a149f6c5f687443e0668698ce994e0b77cda50e675e80005ad41128eb8700e4271bb7c28b3cb174c698d4b66b0dc000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs547_eq : W84Factorial.interval 3 547 110 = lhs547 := by decide +kernel

private def lhs657 : ℕ := 0x164f93e8a42bd6e2885d84c1d831b3f443fd1c8cd09015fb727307684e2d4fa948b6ca871d3370d081e3952bf543dd92054caaffb977506c5452e0a1d247b38b94eecdf467629c646305ea8bf4935d548420362dd16742a3af8b404190d78c2d400e79f6c1f0c3f8a9e47aa92c5b972034d14f9a300000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs657_eq : W84Factorial.interval 3 657 109 = lhs657 := by decide +kernel

private def lhs766 : ℕ := 0x1a5d6f58877a2b169a9d23987b5429027bfd84a3eb3cd6c216c820693dfaf09bf465d69459ba3ef88c6c362cb0382f8bcb9dfba2e32953c4a5f27d8a5af5758d84a7f27ee21975a83e04aa5baa5e111169a76a791f74ee7b58fad058594c9f6adb8c1b73ab369a84c5d81847a9edb514bf28ecd2dc96c748000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs766_eq : W84Factorial.interval 3 766 110 = lhs766 := by decide +kernel

private def lhs876 : ℕ := 0x6d03caa7fd10322f972ec94b4687fb9244658115667409738d115ad579f26ffbdd8226c9c619a913d997f982f66c50f73c091a69f26b2f840af30c6734b3f6ef861a4c76e5a0fd43da6e0486a32ebf399a10608f25c79a49a073ca971c860e78fab21d4299593049b9673b68c06ef23eb1fed66537ae5bf004000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs876_eq : W84Factorial.interval 3 876 109 = lhs876 := by decide +kernel

private def lhs985 : ℕ := 0x1291149ea5c04aca2bd1611c7548a4afe423af2de94f84908183069c1042eeccd2920565a3c0dcdaebf9b5ca7270329b78c7eb632f41efc352b6b2014e89f40d6ae1f23ce535d2b9b2a8d4e017f931e5e1f09c04aaaf66b8acfeb84a4ee34fdb809837cec89a68e9f3401cf2d974641cd6deee469c85757d00e8c58000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs985_eq : W84Factorial.interval 3 985 109 = lhs985 := by decide +kernel

private def lhs1094 : ℕ := 0xf17a80b2e49c02c024c96483ae1a2da309a38b794ca0069207061e3a444051e2ff98ed2d962f439c7fd734cdc35c0d2736cb4b34d606360dafe115737836c281a72121bf6639566d737b768e5a47954df9a51db9fcf47b7bdbed9bfa9cb7d74bec7852ca8e700b0afa7ca91b8e91c4affc00a2109d70197968b018ce2d000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1094_eq : W84Factorial.interval 3 1094 109 = lhs1094 := by decide +kernel

private def lhs1203 : ℕ := 0x1760bdfcc13d05d6c2aa54983d6a26c000ac7288a24179c5f1f0d1ec7483dc614f17b4041b4267c3f613f402adf5d98961de32105d3a5f6116bef751d8e65a81f1b4df19e47e35688371cb227a80579fde972c695f65cf53fab52f525808c6e3c3b272b94311c2147ccffdd2ab103b5a18721eddd2a8bd4d269f1e80e0cda27d0000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1203_eq : W84Factorial.interval 3 1203 110 = lhs1203 := by decide +kernel

private def lhs1313 : ℕ := 0xa7a4d0f9d1e052967c8e8972c51cc4117374a10138766e5467362d3897b45bf92d6280166dc196759766e464c43ec7c277e793717b215f93c74caef209969c17e9e1e2f749413c2485933405da15f37ca98d2ba92723e0d64a62760068d25ec4280fd6968b5bacb0a0eefb510a2dd19ad611dbed953c544a324002668ae179a5f400000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1313_eq : W84Factorial.interval 3 1313 109 = lhs1313 := by decide +kernel

private def lhs1422 : ℕ := 0x41c6de4c6f2f8f3a88739bcfcb612315faa07b998c2b46e019c5b7782040a594ba0a3d41f0a62458e9298c51f7d1b371c4f79e53d3cf462a2e1a95ee961c8ab32261e6e933657088dda7eb51722647882f86cab910210ccc1cf93b0208b1030c488eb2683d48615a2258ba843e7e73e872cb4b608fa8e6e138a04405ccd46d2b63f6e4a800000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1422_eq : W84Factorial.interval 3 1422 110 = lhs1422 := by decide +kernel

private def lhs1532 : ℕ := 0x6cefb8a77a8db7fe511cb2422665127c87b9d199245414d87a937e99aa3eac0cc8da49eb52b97d0e496925ed27a9e8922ee43da9707c69ccd9c8e4e88587481cdb882e170fae756b9ac38ebdfc38175a5851484d6370fe388e6b236abc64e0a4b574db8f94dd46b3b03b2b5c83f58a13e0d943382c47a7aade1ad60ee7b47b758fd4420000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1532_eq : W84Factorial.interval 3 1532 109 = lhs1532 := by decide +kernel

private def lhs1641 : ℕ := 0xff66985477bc0ea7f71b05d715a90978495f69a5ca9390d41bb6e7725988dd0475acf00f53b4e4ae3b6bc5c69ab691416cb08dc33870dccae2766b18e008809bebe9bec81f604532638eb5614190f37dd97cb38dfcc018a1d11c17c871d895e245490e2457b797dafa011dcd33152e19b50731e81900208dcf62f0a5a3142392e06cf177f7f5000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1641_eq : W84Factorial.interval 3 1641 110 = lhs1641 := by decide +kernel

private def lhs1751 : ℕ := 0x8a91b08f07547a973451185d51570643081ae3debeac44263c2ca20851d001da7e53a9fc4250cd3a003a076255d5095853a29da9187bce45a82c22811e5f2b335ecfe7c9e2488f6a2553b9eb0491207ee1431c8a148e2fcee0b14c645524128d8faa643d19fd6ca7503bd6008294484b5a8463023be76bd480aecd9aeea9f605db307aa805c4000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1751_eq : W84Factorial.interval 3 1751 109 = lhs1751 := by decide +kernel

private def lhs1860 : ℕ := 0x14380b33c517772e528cbef12303d7962771604bbd771b826df2b9b654d369e7236db5a8ce59d80ed5169b6275eae67b6914f050815ee32eeda76b2e2279b49ce39ea43fa51b5f2082229acc2824be6e258d33c10c9a8b5b6493d03ea12e23683dc45e12377175068d7a2a1616ea55ea798aa6de96f2f31b27a26b526c1abfb52e81fe308a8899e000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1860_eq : W84Factorial.interval 3 1860 109 = lhs1860 := by decide +kernel

private def lhs1969 : ℕ := 0x211e503b2b78b5d84b881a0408c8c1821f9eb828bf4deed024f705b87272e9619e0990ccd64d1745da44e13056156d9130e78954db9bb9bf242ea2b1768519f5174d6a110c5434cfc86124fa6a9603094dfab835083ce0a5e8e95ce9feeea4452584f4f0c92e64c76f76167e13beccae366cad5459399c21a1f2d40ff636e3823fdce06ab1814f994000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs1969_eq : W84Factorial.interval 3 1969 109 = lhs1969 := by decide +kernel

private def lhs2078 : ℕ := 0x1517dcb9cfd57a2b9edbc358dcb3e17ac76e44c1d8a69108af39eba784522af971c7183bb655cc32405c86191bbbe4f031680375c874ceea601e6a6b65b2a9bd4f395a65357d480a14431ceb972fd28609a83419ac4aef9ad96d13370b983858e5b0ff394422da4ec693c26c448c23560e30376058c69ab2bec86ca49a970c8ce801c0cee7591c95f4e214000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2078_eq : W84Factorial.interval 3 2078 110 = lhs2078 := by decide +kernel

private def lhs2188 : ℕ := 0x252fb72e740829f223b55eb8e6ae3884a026afe01af4811a381e00017c42487c46a4332adbdb31ca2ff7459e9381872d33d839115bf874ca2b28aa74dde3ff2ca52083230baea9219350b1b1f04cef8febb4e8225275df9cefdc1efc6f1529105f17fa49a3db8466f55760c2338e9fcae74de16beba0762038dda7bcab08ff6da9eec01b19b39de7a16c9000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2188_eq : W84Factorial.interval 3 2188 109 = lhs2188 := by decide +kernel

private def lhs2297 : ℕ := 0xf17a56863f2184095b1a480a28a1e07547557e9a18fb1d7bd2a31d926b6ede573900107fa2fdf24bffd345823f3e8d72426434893643ff858f68e10e19bd96524b5b7e00c64e4f04a93d2ecd22539bbcbcd6e143a498503be40e15a97b46aadd2d5591b848f4c2bc6a18ef5419d728edeaac469049234eeeb69e8c90927c4f30d123377487df1b66bc01af98c000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2297_eq : W84Factorial.interval 3 2297 110 = lhs2297 := by decide +kernel

private def lhs2407 : ℕ := 0xeacd4b75a68152a5a248624c28d2a3c7322d2b158fc18ad4cc8a2b95963a59f9965617b4426e9f4362d5ce0d23de5fa62b009f47864d9461146079baa2f1fed0aad4e7805dde365cbf3650fa050d20e657037958e2574ceed4820f6da402c68e044b023d892125c7f4bb4a9b97bb3d7e6b18f3b497dc2ef58263052bcdfd35afe338932ddf3343e89fd69487000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2407_eq : W84Factorial.interval 3 2407 109 = lhs2407 := by decide +kernel

private def lhs2516 : ℕ := 0x423c86c3017b61620932592c7352fba134a8ade8bf7e083f50fe6cbd030a8eb5f03e3e052f5a366fa18c15486525d44039eecc5f23499edee278eb2801283ffad70dbb217869c486993d8fa0c374a0a36250de5386b2003ac2bd6290dc653ce8412d2598d9e37e3327ef98d8dbfc192ccdc056a791829d7a82912ea3e769249a83599982a4a639fb8eb8fcaf3eee0000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2516_eq : W84Factorial.interval 3 2516 110 = lhs2516 := by decide +kernel

private def lhs2626 : ℕ := 0x26efb37168d593a2b8f2bdf6bcfd20b22b4fe4b6e2284ac033c17926b9be593a0203aa8b6455b505006029215799752ae36b1a62df9e5c311ab0b0915a6e6d0b2e8ae0c2c3984785d3c1ff62bd7e9bf3926ea3320de5b1d7c8826456c45a36ad60dc193b707a5aa9122bc8ca80f5950283612a33d94a03ce7edd476e64612b1ee3875cce67e278f60b5fddd08774c00000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2626_eq : W84Factorial.interval 3 2626 109 = lhs2626 := by decide +kernel

private def lhs2735 : ℕ := 0xbbcb2543ce5a369047d1b63cc367aa3bbfb109d1b429d5f97fb8fc99e530848cec8dac82ce4cb9438d4ae25f93334aa872fb4be9e8d2cc6a99b2dee5cccc6423a649021b5f99f170bc611c9a471491695279f4657bb032b2122862262d06a3d6d0ba7efc6a6d42337b1d0aef1e32125f3c0717aa02c775c2cebe2812211cc0a5fbc586c787df388314a31d4696d8a000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2735_eq : W84Factorial.interval 3 2735 109 = lhs2735 := by decide +kernel

private def lhs2844 : ℕ := 0x2feb012cbba1079aad057848f4566f260b59db97212243a9332dcce67b48797b72f2750972466ede2546ee908ab6a02d3b15400d1a7cdece8168ccecd539d91d52413bf9c6865ea1d48e3bc424eb4671b2016929fd85020905b4964d9df782ee7772635584eabf6bc3b984c2f30f88a989fb9ef58fb9ee3273755d1ee0f2235f33ebc9192007fbfe63f5d521b778c98000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2844_eq : W84Factorial.interval 3 2844 109 = lhs2844 := by decide +kernel

private def lhs2953 : ℕ := 0x7d538f5eeb5532657bb2ae60ca7f29a9ac2c312a2bed8a4f977425a62cb0c2d79c391637cf62d28106f977c330375071e92d0e6b694523d2e1cd5719e35285b67c17bbab364890c01f3b6a1feb41344277248eb3ee2b5f28d4af1791c76d13041ca317ec4f23e75ba5668ed44b4b463586a0a3f5c987476691378e2fac0b9a4106e3718fefa8468c03601f76ec0e417debac00000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs2953_eq : W84Factorial.interval 3 2953 110 = lhs2953 := by decide +kernel

private def lhs3063 : ℕ := 0x20e4a297c7c3b3607fd84265e96e52273805d4dab45c6382574d7ba7788e03b70efe5a1f82093f62cb46b170cb9303ac4c11677ad9bfbd254b4dc879405e4e458ede9b88e21a0aa6de9481022355642a5b4980f6d893d146f81853c7683113e8e6b88858e6c9ca48309ecb618eeff9a438cc96665be3d246cb234a7c9bb89344e17669d71bbcac75a4dc6d8746391d1230000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3063_eq : W84Factorial.interval 3 3063 109 = lhs3063 := by decide +kernel

private def lhs3172 : ℕ := 0x45ce739fc52aab078dc825ba8c160dcd2baf9d0bc72d1b1dee919a8e88179b0a7d11c5c582575daa3245251671894705deb7a3e54359b2f65ea9d49fe146ce7c2e0bf46415550f64c3c1774b5e8e98daf1e20947e0942a1c0c67b818ea4bd7b2685f827e0206b81a9b8c55dc9dcc3827bd85f195f5a87a98889bd12758fd26c5c7db79553c879b711cea99dd357d8b114c0294000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3172_eq : W84Factorial.interval 3 3172 110 = lhs3172 := by decide +kernel

private def lhs3282 : ℕ := 0xd29e90b1d13bb317eaa99d6893b4547d93c6fb6aec2c2c6e629dd34ab27dc5a18b752b9b6b137b86e9e56f260d67f79d2d8d58465fda5f0069e467c313002cd594b06463b6b0617f84c44eef518df92bd81eb42932d831f6eb2a1a46046f25d5e5052c23d03a60d2ea59918c5c765317da13ad1ceb649e848f7169c5796241ac3835b84fedeeb701190886402b3117eb84f9800000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3282_eq : W84Factorial.interval 3 3282 109 = lhs3282 := by decide +kernel

private def lhs3391 : ℕ := 0x176497723333ee93b41a55e8e3f87a67afe0e420a9a3ae5534c098db9b487e958b9c507c32d3f0104e2505b94a8db9c085b408080b12eafc7e60385723b1dfd0dac440efc9896d3e9589a5afcfde84a6eb5ae7728d16a6b498e1bab039cbf7819e7d508abf0d9bdc6150da522912c2b55a8f4c29e4614b048aab9ce8589172748b9ce55187a5674d4cb776ad01e9c1a645da24c68000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3391_eq : W84Factorial.interval 3 3391 110 = lhs3391 := by decide +kernel

private def lhs3501 : ℕ := 0x34a25cc14957ac67ed226ff6e2ada3c2219414ddda2356e0f5f2e71a9905667200a4e5bc669910da120ec49055adabcff1074ea206e69b545d94be9081ad792a9d0261f4fb6e2cd2d71199ebcb2c8690aa7e560d0addd3e7644273074bbb42ea541319d2b4caef98c514a6d15d09828e3d40960da3b4de02a43b13ebe6765369a50ba8977209e21e2a02e1e5ff98306cfa85764000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3501_eq : W84Factorial.interval 3 3501 109 = lhs3501 := by decide +kernel

private def lhs3610 : ℕ := 0x587cff24ba5c810c0fccac43dd05ea674c16d81ba508cc51e7e0ada521cd3f780147b0cac4ba019ee69da95f1b3fcc29311d29bed8e38fa16376211997d590f44e170268b1294b55d89839341f318b7f718ca1a66e3a3346e216191538251ae104073b8fd3ea2de7fe08d11bbafcadb712925f256808e1a4080dadb0fb8c74c660378524de0c82e8665d4430b58d3b585d4bd5ea000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3610_eq : W84Factorial.interval 3 3610 109 = lhs3610 := by decide +kernel

private def lhs3719 : ℕ := 0x8713b2151b5cabf4a17edc769690d2d077912a40a7fc109c641fd31d721eba05d5e7f9a2ad6a1c4baccf328a72c394cef4660db4b88c5b7f84dcb172dd954c7f8d2e7a26f5dd93d4407d473dc94bb8f4dd720f87feb9c3fc34ff4bfa8ff3b2b8305c6ce2f9822c086fea6959b6923c4c6a23a8002fa3f6fb89113a2dff6fbb798d9996d018b0ff864797cb61890f37ba2b22a6d44c00000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3719_eq : W84Factorial.interval 3 3719 109 = lhs3719 := by decide +kernel

private def lhs3828 : ℕ := 0xb4f22c1f7615973362b6f0522e70e30f6b6d4d4be94b5a74383988c4aec9381305d7804c1394c95ad7c471cb5d0b07e4fb119ebaa1b2f1ee20617ae764ef4ef136f9a1e76876b511f29a87e44e46068aa6513b3f4a5dc113d8a7b544545e806a5b2e8a5570cc5540655a15f9a87836d330b595511196d2508df431c84f04152d342f4b996f0961d134f6c4fac85d0abbb61df03bcd1b0000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3828_eq : W84Factorial.interval 3 3828 110 = lhs3828 := by decide +kernel

private def lhs3938 : ℕ := 0xf769d3b6b06be7ba57f645a41673cdcf1d88d68f7aab1056c3ffa01e13b6522dbc5526788a29efd7a5f6e4b9a99c18d7e71e8ce03a3f2fff379ea0d7a4a6828dd3b3fd939f23dffaef47490be6c3389d76e73ea39b32ac5afa801661853f3dec0ba085e5a8edb3f59485d5d14a4d396cbf0067403bc2ddcb7eb1496bcdc8d2c7d370caf5b32ab1281c40fbfea63c95e651a3d5936eb800000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs3938_eq : W84Factorial.interval 3 3938 109 = lhs3938 := by decide +kernel

private def lhs4047 : ℕ := 0x127bde7869a397ed6b665a3fc52d87891e08b5dcd24b6f1d0eb05c54a0ede94994ef18e1beb47d8f2e1517cae70a20ea9a66f27d15f512117a391385a613e5d0f882f70334c1f10c055c77a1d8d27cf91786843f8f729f03cf64488f1d3c3a6f1478a667b6ffac740c1646c3c6d27c085c65a5ce1982ba04fecf6887b699cd956a18ec198993852e2aeacf509b6a5aa3ef0dcad677f5cbc0000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4047_eq : W84Factorial.interval 3 4047 110 = lhs4047 := by decide +kernel

private def lhs4157 : ℕ := 0x14640f39adb3a683434a4d5cce035501f77df89085dfd02cd5ed2daa850af23976eecadfdb7b861272c2a247dd1f751d9eef3888061e3dfe9692cd7b69d8019533b1e897b79ad036031bdb2400d1d07d895dd410e1f0a46ac444d468ee5181d5b590bf007b7fcf5cc506cfa49bcb94177d91b0ed91093fb0f954f7363841acea6f807a82dc518eb70e16e3f138b969c73e984697aafa4a000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4157_eq : W84Factorial.interval 3 4157 109 = lhs4157 := by decide +kernel

private def lhs4266 : ℕ := 0x16111072ebc54359ce6b6e3d3f424184351099c10521fc7316ac3e418329e84faa0130f481cb064b3b0e23518c7402f86cdd6dcd563d1046458567a4ca2f0ae05a129bb50a67690018eb76ab2184571f8140ec2633ac4ed7e634918c203d5d91a368eeddf5501f6032ad45b0b01857ca68a792fca8a81a985a00cb5976d9c58d0787fde2a442c0d4b13b6d2f911f05a36859350267bd7a550a000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4266_eq : W84Factorial.interval 3 4266 110 = lhs4266 := by decide +kernel

private def lhs4376 : ℕ := 0x1403a14adc7bdf254ccaf01f6b21fa381fb57795a68e7d8026605fc6ce921cf66b41ea7ab8213ba68307eff61314d3ce1f487b7ad2955e6414d43b3cc31f07ed4f8892b2220b4d47b24c0e43b790f029106ba6de8cc87d077f2c5dd149d7a2686c4fd5375709e5910dc10f3157293978672ff134befaef38b0aed9d491ed20d9c53c4e3d9da006d21867423e6ba13c85e6360bc76d3f54d8000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4376_eq : W84Factorial.interval 3 4376 109 = lhs4376 := by decide +kernel

private def lhs4485 : ℕ := 0x11b2baf0c6e0d6c92cdb658659b9e7bbef2bc4a5ccb47009c46486ac57b9af87e8d11140d016e765c9c72f9abd1e04137d4d9f81b272017b84f68fa2f2c685ebfe93fca799a99314148b2292caa760662eef5cce182a427e56024b67c381fc7706f894b3511706d01e896eba748a9b8c07d97e5773037cf31282b97543679bd3bdaa80c61484c294509d825fc981173ef35a1abeee82771c8c00000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4485_eq : W84Factorial.interval 3 4485 109 = lhs4485 := by decide +kernel

private def lhs4594 : ℕ := 0xeb240dc36d1960dc95fd4dcb97046438331fcf9e4b510272d8c31d8693e751342d4b200dd9de23a6550b80b25713f34afb2bcb4a6885ae956dc478075b56076b290ebb4e84d33170f7ce9ea3307eb9a0ae21ab0b2fee621bdb1ad5485a719d7b3295058fdcb36b505c923159cf5ae7e30fbadae3ea1f9dd6b719a1c79ff730ec1282e98337ee9b49bc22c24b6e6a5216be66a37576aac601e000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4594_eq : W84Factorial.interval 3 4594 109 = lhs4594 := by decide +kernel

private def lhs4703 : ℕ := 0xd809a1370571298b4e63e9b0dc20b5964bd590e66f6e3de4ef27c35589f9f977721ad5ca3fd70637a6a6441e8133d3d6c9929f4bad2aea2cc1d512fcc82cd319919ad54b9f77cb8204a44a2352ba0ec59073d2fdbbf523fae4ca9075e5b18080cb670d7e46919b57977930aa4f54f110d413a004649efd459fa2ce9ab31f0bee8ecb90b3e5f84353b31739b1de888003922d151e222b5493080f8000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4703_eq : W84Factorial.interval 3 4703 110 = lhs4703 := by decide +kernel

private def lhs4813 : ℕ := 0x8ae334e063664b016d0501f8a3ea197e4047ed274907408ab9eed44d3612b28e74dc6ce3f2e7075a184f90e8ba92db76a4457ee52adf50fac1a12cfeae3a2bfdce24bf98dbdeffc4734320d8ccfaca5b17bb9e5ef5349177c2fbe5b9387ba1a7c16ea8a898645ac6c39c287fe42f8823f68642e46a338f66f4f2016e662eb374d82564f3737f96c56df85531f66169d9ae47143dcdbfd94a92f000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4813_eq : W84Factorial.interval 3 4813 109 = lhs4813 := by decide +kernel

private def lhs4922 : ℕ := 0x7738ae8edfeda80f400fbdb394ba17bf9b3bf35367f150c27fb9df2825c31c197b9076e140424a5145f362cb70dfb3e4882402c5e3e154f18666ff014eb181df7af3a785f4f0ab8ac1bf87a9262d02f8eb990e49c1490c6d722ec4df1a124df85323fa967ed59c0cac62cf63ab4ac1569d77c78cd4faa57d5b79d2cb6cb86d3d7516788acc82b1d4897bb85070478781230df37bbb80db1345baf46000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs4922_eq : W84Factorial.interval 3 4922 110 = lhs4922 := by decide +kernel

private def lhs5032 : ℕ := 0x41c5b2065278788dc43e617548f3d5e6814ff55c29195905d38d579b2d3d74093e4c1eac0096a1e311d4d77dc155ced50a7ce9773e3e75fb666af52afef08cadc66f8bcec1ddd2b754cdb0dadbc09f00af2a021855c1a694277eb8b67d5676f095a68767da30a66a84cb1b082c50ca384aa890f227b7653cd508d3533aa3e86602cdcc183aed2914e2ad87125c68d076825e1eb23efbe7714cc20000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5032_eq : W84Factorial.interval 3 5032 109 = lhs5032 := by decide +kernel

private def lhs5141 : ℕ := 0x35283dd41991a449d8bebd9d19d5abb14d35211a4d3f4c6f00d2a7adbbf2c30cee81cc389cbe9e8e3ff976d328a05991780d91f8e7dbdfa2eb4f1048562a5e7e42de598e76307c439083efbee76dce53c045c28ea8d6c3f0d3a1759e6e90b210f29f853a97edb79c3f536e80ed6c0377f8dd8fa2800bfff1296853ca76c559589119e5bda86d892333c182a3578c89b1bd83d0f2009ad92e9023c937c000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5141_eq : W84Factorial.interval 3 5141 110 = lhs5141 := by decide +kernel

private def lhs5251 : ℕ := 0x19714a70c6dca267e2006ad5db2e275979657cd94123ab79acc71bce36f501f81777a3e39c85029dac0608a111a25ef3cd262242dbeefe8de6d8a4b10560cf30dbecf44df16f15a04b1675f1ddaebec85b72132369dc1b9b06b1670705e3732dc0db8e304158bf504dd070c653c0dfa763aa8ad79b6a0b4c8c85c1815d988701354fa2fef30c2ff01bb604fca93239145974ed94ed5a4f1e1a38b12300000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5251_eq : W84Factorial.interval 3 5251 109 = lhs5251 := by decide +kernel

private def lhs5360 : ℕ := 0xe98c3ca5d6f3329c4f3218849d73c2be2e2e5860f1e6d192e5dcb847af6e8c57068350466e4e14eeaa739a4621f5ad813bf8600f60b6cb9bfe2b29117038abf23226d065309a6d7d584ae1712d9825755c0bb8345a55ec7dfbf2f179bdb7a4bbe7d7953e31af5aeb1c14bceb6426f222bdb2f6db365b0da993fa2560b8fffa85c944225a29440e9715fd05657579e2e04c6cd230dbcbd5bbcebe3d8000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5360_eq : W84Factorial.interval 3 5360 109 = lhs5360 := by decide +kernel

private def lhs5469 : ℕ := 0x803264a8c8a060b8b57e95cb35d4168e463120e789b259171fbed199769b612edd975bdf1b8779f7d437b3907aa18c1fc4a7c87c1c5c216391b226600621462ec765e6b61bc49bbb583643a10a386ea97ede9a4ecffd9cbe79f4754fc2015f18ef5b5c504517068659312016c83ea5c2e47f0322e32cab6e6dded8bf499f79c608cb73cafd0ad4f322b40ec0c961eee6fb7d949ab048b4a109b5a906000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5469_eq : W84Factorial.interval 3 5469 109 = lhs5469 := by decide +kernel

private def lhs5578 : ℕ := 0x5da3b26627d0fe4f2aeb48d539d801a3a39075272405b8174e0578ae2b0d88829d61a7218e063c5801cca5b4460e518fd198931b8d11e1b79e8c727eef1bc5cdbd17d0607023aff036d480ac9d911fd7c9a78ecaf7012802876870c721ba0ffe671e716ea2817e79f5e71bf98db91e923b97737fe8eff2ef9f16c1bf2d76c773a46ed322aeb4006f1b6ce73f3ceadacba013d20a85c0c7fb5be6063c04ba000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5578_eq : W84Factorial.interval 3 5578 110 = lhs5578 := by decide +kernel

private def lhs5688 : ℕ := 0x22b6be415d84abbae281d59801bd6de5797cb20ede9a334f0673dd5c740025e7bcffc195fd90fe6cc782b31231f5946bca963624c09a667563da7ae615b7decb0a2b0f7c8f0098cb6466346cf4f95489085b59207b7c32305e68463f86f977fd6a5f0a6b386847d71d6599290ba6f15b05c6536c5beb4c1b774f0eca1197f55e7e948834d792ba9cecde7fb78a4eb87383184f4df363bda443741016d8000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5688_eq : W84Factorial.interval 3 5688 109 = lhs5688 := by decide +kernel

private def lhs5797 : ℕ := 0x184bc9a68ff067631eb68047a6c02d5a8bc15608f79ae77258e62484978b9b297029d16929078f6228e2cfadfc27d05de817e83b34162ea36eb9bd513345bb42735b189ee83ca2d8ad77c7bdb18dd1c940fe8d630e8d74b402b8dce9156f9b56f318c8e04bfa3afa76d6b8130b3a62f4288162ae6321989ad37ee653e079e45829da3dfc725503855ff7cc4ede97190fca1e2ec2672bf2b46458450fc4a8e4000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5797_eq : W84Factorial.interval 3 5797 110 = lhs5797 := by decide +kernel

private def lhs5907 : ℕ := 0x8054abb7593e6166644a06462ee029c772c4e8339eef0dde801e983794dc37bf92d00355632faabe1f12e627dba142d884efe3b16ca1fbb78ac2ab53e3c392ba12b65383aa173988f14ed732f4e8ce7114b1893339bc1af1856f97f4a40e1ebc49d1e7f0fb246ea800db0641dfcd583e67f798822ef1d49463fb889db7e064e636cf37ce295b0d6653c7426817acbc18e076caaae43f1c5ab81f43b5dc9500000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs5907_eq : W84Factorial.interval 3 5907 109 = lhs5907 := by decide +kernel

private def lhs6016 : ℕ := 0x56731e5613f99607c2789d2a39d792f013fca41853950249289ccd940b6c3c17311d9515b87fbcd38929ac992acc9d6531305f9760dd6f3876c6cdf320301cad92e1e2a14caee56194679ba4c0dad9fcc46e47a82507929a8f54b8d13a184ec46cbc03b663426b940843395a7af46ba4ea466f4308d2aee3b015941fb47ddffd2b0ce71f9af4cacde6459870fdc9048577c42f1df8fb1a341f1a1bbd516b7c8000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6016_eq : W84Factorial.interval 3 6016 110 = lhs6016 := by decide +kernel

private def lhs6126 : ℕ := 0x19976e2fd78d2ca60ca852c5d3829623a1b27e4b526fac9f1a0a8d20f29cfe8ca8071728040c85ca44168d5a80394fa42376997d21a89fce33446aa137ef6bb77cb620ef7ff25365ce5f7f82a3d3608af81742385a3fd8ade8c3644927649f7762e22e5ae7060c4b2e17b5a9c59c4e1cdfa7e80515b5e1bfb0306d188b924adda6f785e4f007a42fd69137e0790be9fffb9416118c4d0457343ec587075a0000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6126_eq : W84Factorial.interval 3 6126 109 = lhs6126 := by decide +kernel

private def lhs6235 : ℕ := 0x10a8b843fea2f40fd5b08449482dcb5d6c9ffbafd3f6b467d851f1cc44e140850d8186619d3f7e96aec66a07b07fbc59ccb8ae74fcbbc928523faf827f76823eca60c24857f04b12460a31faa0249e63d008bbda6f82e38901062bc125053724de0062a6ae34a664ebf4623232931f709fd2fa4eef4aadb8a0f32fca62d96c3cc017b551a76c19a5307686331cbf32a5c6f06623b9c149e1e2337cc9a450fb888000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6235_eq : W84Factorial.interval 3 6235 110 = lhs6235 := by decide +kernel

private def lhs6345 : ℕ := 0x4733c65407d71d83ccffe0f9ca7602989384d61a4ddc543d712d44614586e210d25f6f8f265b21325ac9be250ba9d08de792e5ee368a83cf4c38d332589e8d31bd32a0e59b552a205a8bcf21f1399fcdab80646aa06349abd1cf1b664d7d3c7f554810b4de84c271c90338608c1f8d6b600ba6ab55d7cef4385bcb6f3057093c7e8f6ee01b250de9082cb6247765282518795eb5706e18eb8bdf6664c2a459800000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6345_eq : W84Factorial.interval 3 6345 109 = lhs6345 := by decide +kernel

private def lhs6454 : ℕ := 0x2cf258ba9d7ee7237cb307d184f5a0a6774f957e52d28c8b25f45cc2bb084092dc23fa0e78d47a3fc77ffb6e20e212a27d5dfa89958df58f2bfe95c46492c2b8f9c2a8d1bfd5c364659847a4c05b7dbd740e55d4e859310e73c2df503cd01e23acdd9b1444b04e46ea994fa9ff197dc305964ed5b1b7721a5495d47e9cb8fcffd05d26a903cfaa3ba18ee3b4fed4cce491fbd4eee08308895e4a19fe77d30351d4000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6454_eq : W84Factorial.interval 3 6454 110 = lhs6454 := by decide +kernel

private def lhs6564 : ℕ := 0xae582cf9680b53b13af68e9a572a76272c1430daeec194d5aa992a122caf63763eb144e894f466b6803e9d141848d4f9220292f7829eefaa3d6fb40049165923af85eb0dd2ee0a68d5ab917807b11785f9dfe6c345576dbecb526a09de7f03ed72e8341c1bfe503c87f2d3e6dc78b00dbd4b1e964fd34624c34028b6b68159feab5e2e744a0014a3256f854d7e403fb69ecaa183064b5183f9380fbb8574f70000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6564_eq : W84Factorial.interval 3 6564 109 = lhs6564 := by decide +kernel

private def lhs6673 : ℕ := 0x6b0f014db22b62f54caa8ad268bfebcf3324703d3316832590f4ca57374427064fafae01f28e754bebe18fc5c199d94391eb0c458b99f7c6f173a277223c490d056852d91ce89dd035db17e8c9ca14a283d202cad206e08d5a9f00d470e9a18ca61238f34e2f995ac8396e38ab65f6bd2a6bdb0770b8bc46889675f6ac028c85eaedefa7ea86074f95dff13191b8eec15e8383b9f75bfa064a429ad1f356c0c872ae00000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6673_eq : W84Factorial.interval 3 6673 110 = lhs6673 := by decide +kernel

private def lhs6783 : ℕ := 0x17ad662bf70f39bf3272d95e524aec82e42621e49fb2a57790374a8db3ebd179d20647c934d81d7772419cefe981101ef97e7e2750111608a90be508233eff26d6fcf37e99c24ac82eec1e4dc69939a43a631008665f62c8f9545bff50d1844c138ce28b3a89f3eb650d91025b34e2d1ad315a36d34f813c63a03fc91bdd93f849ce88ce12ee9c2b4af5602f4bdc56e1b4f2237fa7d706f7a1d2b788b8ddcdc1e000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6783_eq : W84Factorial.interval 3 6783 109 = lhs6783 := by decide +kernel

private def lhs6892 : ℕ := 0xe2ee01573efe00ed510e6415f10c314563c06dcfc9b291ffa7e4946e2bba2dc786139fdcf4b3632c8ad294e39f33932b82ee7e0d0f82a5eba5f9e224a68ee67edb0347422f0a6c513321ce39790fb55dcadb097761eeff0efdaa67a84e28d56be064caa9f3bbf5689e2575b77b81f8023479e55e9ab18a625b6fbe15ad1d2d89a671ba611e2b00befcac145970e2067a066806b98309419a98f42fd60c5795d96698000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem lhs6892_eq : W84Factorial.interval 3 6892 110 = lhs6892 := by decide +kernel

private def lhsProduct : ℕ := ((((((lhs1 * lhs110) * (lhs219 * lhs328)) * ((lhs438 * lhs547) * (lhs657 * lhs766))) * (((lhs876 * lhs985) * (lhs1094 * lhs1203)) * ((lhs1313 * lhs1422) * (lhs1532 * lhs1641)))) * ((((lhs1751 * lhs1860) * (lhs1969 * lhs2078)) * ((lhs2188 * lhs2297) * (lhs2407 * lhs2516))) * (((lhs2626 * lhs2735) * (lhs2844 * lhs2953)) * ((lhs3063 * lhs3172) * (lhs3282 * lhs3391))))) * (((((lhs3501 * lhs3610) * (lhs3719 * lhs3828)) * ((lhs3938 * lhs4047) * (lhs4157 * lhs4266))) * (((lhs4376 * lhs4485) * (lhs4594 * lhs4703)) * ((lhs4813 * lhs4922) * (lhs5032 * lhs5141)))) * ((((lhs5251 * lhs5360) * (lhs5469 * lhs5578)) * ((lhs5688 * lhs5797) * (lhs5907 * lhs6016))) * (((lhs6126 * lhs6235) * (lhs6345 * lhs6454)) * ((lhs6564 * lhs6673) * (lhs6783 * lhs6892))))))

set_option maxRecDepth 32768 in

private theorem lhsProof : W84Factorial.interval 9 1 7001 = lhsProduct :=
  (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs1_eq lhs110_eq) (congrArg₂ Nat.mul lhs219_eq lhs328_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs438_eq lhs547_eq) (congrArg₂ Nat.mul lhs657_eq lhs766_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs876_eq lhs985_eq) (congrArg₂ Nat.mul lhs1094_eq lhs1203_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs1313_eq lhs1422_eq) (congrArg₂ Nat.mul lhs1532_eq lhs1641_eq)))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs1751_eq lhs1860_eq) (congrArg₂ Nat.mul lhs1969_eq lhs2078_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs2188_eq lhs2297_eq) (congrArg₂ Nat.mul lhs2407_eq lhs2516_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs2626_eq lhs2735_eq) (congrArg₂ Nat.mul lhs2844_eq lhs2953_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs3063_eq lhs3172_eq) (congrArg₂ Nat.mul lhs3282_eq lhs3391_eq))))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs3501_eq lhs3610_eq) (congrArg₂ Nat.mul lhs3719_eq lhs3828_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs3938_eq lhs4047_eq) (congrArg₂ Nat.mul lhs4157_eq lhs4266_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs4376_eq lhs4485_eq) (congrArg₂ Nat.mul lhs4594_eq lhs4703_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs4813_eq lhs4922_eq) (congrArg₂ Nat.mul lhs5032_eq lhs5141_eq)))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs5251_eq lhs5360_eq) (congrArg₂ Nat.mul lhs5469_eq lhs5578_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs5688_eq lhs5797_eq) (congrArg₂ Nat.mul lhs5907_eq lhs6016_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs6126_eq lhs6235_eq) (congrArg₂ Nat.mul lhs6345_eq lhs6454_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul lhs6564_eq lhs6673_eq) (congrArg₂ Nat.mul lhs6783_eq lhs6892_eq))))))

private def rhs0 : ℕ := 0x27d0bd7072e06d36ae4a004aae79387c47a756f730aa45ee5daab1d94431751d1b06f766d3d9a795e4a5aaa8b2aa8fa6171f067100c3c4f4e2bd5d03aa3fde21350cc959a9cbbe736e006f90d8c730c9c339c4891d073f5fcc7ac7cb2081d735944f03da0d545eb7ff0b4a55c2d0be6cc8b1136d243a9888d80d40dc59cb1adbeca923880d11eee2266ab4b84793274467194e3f070b50d96177f2f438701fdc9a95a7e58178ef294794a61e49fa851530c4bdb733c83456ac92d591a6fbdf7e06c980d6f01527d664f1bc5666d77394455263d8f4745a77237932b9944e33321bb023d5c0dadc7fdd2818f9b041456bc98c95c4bf2415d764c14e358dee01ed456b075e4281e17788d710fb0bd23771148984ed841a678ae57fc99a470afe4d18164909877917269a72b601aeeeeddb31071d16c8164c358693e27b3337403fbb332f52d62ed35be741ef1e1eba5747d0d64715da6f27dda44dc79596845a93610872e038b5a2337c555aefcd5fa24582b1ecf728c4e0ef112839ecdddf391f29def60b0fa009fde9402262cb15d594bb58e69f47b04e15f3c6d2c18b2d88c93da75e5079307dcfbce99898f6993b4870d49b41492cc867c7ed4037e541778c672444e76cd1a0f06431bbd106ae6da2730655f95ca0466039cea32fabd36726c65dbc1916bf123c320267c87dbf148e87bcb1b0af2db269e2260da1e837b17d0f53ca1344f37d5d5df19a6f8ed9590aaf96f8514b28cdb4cc4aef9c0d24601a541f7eae39a6fadf572db8a55c16be5fd850a12c7651721b11b351460146b594c06234a493b9cfa22a40a6dad5e34367bc240e51d7f69d90ed5829efb91602b0882889f5bf323bfb30206a2135d05427f01ada8b9f2ca5db4011b9c002b8f1a9f260ee47df72ab00d4ea1169eed68cd9ad71f0efbcec786bacf0273410726203525682f8c41b25652c900559e9e230a5d5e30f3972b0427441507e8998099dd5517702cb11eb7923b0a5829545623eaccdbaaed0072bf7d0447699d9c7f27111e188995cd70d1cb6b9cfb722ee050ea1e91e6ff64d898598bf0f1ccfc5b3b383c2f328dc9fc5c60163022320cc233f1f0eedb6833febaed808ef9c03035d313114a9454e0944ab54aafbb420657dd88c3fb740f2c82735f25d98cc0fe3531022b0bdd005c822245d84387057ca1f107065f8d0e8585ad320dd00c77a0f8b58e9624d0d57b3effe8639b23981082107bc305ad56816dee416aa2a0ad3b92a438e7982a27d31e67188c8551fdb4b232833b315dd2a2c1f3b814b4e6c31f1482015accbef7ad15742bb65362283c6f4d6d7db609d8d9e5e24d61fe30453da9db6f9014bb20eb414b762a447877ebc3b52932533adb4d44cca82a947099793207b9f28c118515fb123a9c145e5d5bf32c1e9a71b4e6ead3edca773f4d11839662c0d0dc4e02354aa4b089a8726b75f6fcd293f70174d289d6cfb4551fcb46d5759fe62fdba34e1c5f4da247df98d5d14c9ed7317e102dd34786fc26b22634f70c8636103d1f4ad0fb3d7626bbf8e67532b8d4ef724e44f9373c4386abdb4af2958efa56abdc8de36b78f498c3cf7ad88da6d88da07d8b3b61810f72716dcda51789b61977a73da821591459301b64403ef86ec960a16e92a01cd19cef0aa2439fa9ef1dec1d1f68327e779437bd92e569cfcdcbe606bb5edfd20702753205dfc2f14f3f00d5f694d9666fbb17869da2adb37b6f70a677b322a8ab7a30fe35116d99f84b0746f092466d5b5e39a44fdabdaec709e8c6be4b4b0913216b304d0eece886c41b221023089b228e6514bd82f5b214f8849215d97d48651f52f69206c0039b87ee9a43c007f8ff883df3091b266aadac76055c4c1f7a623742023ee77d2a90def73e1efc2092daa1f01c29c2601c3e14fa171aeef30086127904ddac6216d9cbdc852b82feb07e1168bb536dc09bb90d0516226780c4e3c68aefc98524c597df296dd8be46316cd9e20db24d2258f0d59358478c34c70037040285557a34545e235705bdf466b0bf58cba57d58e2319fa45a057b282e573b4de50011f6cb797831ef69a11aad43070c328ecb6b6cb725c1016a942b38b61e5c2808086a2d82fee87ff745c6456afd5cd7514088e7cdd37c1971e6d7015b83a05bad3d260872b4fef33f71dc02b68276415260664ac7e09ac963d168aea571e760cc662eb861691f65bf0fcb3b268e1a0b5a6a2bfda22f3d662b19e19e1f43fb286188f5d834e5941c8705396f1b0430271ab6cd7075268f158d2d045c5f19ad504db9e2dc1bad2fcde788c4d824b88403e3b7c1d670fe938e414fca2429e9a2d16e90199c2d57e98fa8487821a2b3059e3c7d8f1c1e522f953ec311852dcbbc7d50497ea60af5cffcf2e4f9eb97cd1d5b974cad71c780a54cb31a52f123bd68ac8ee4fac21f04609d30ea4eb01e374d0f28c51ce19a4068a164e00e1b185e14d72acb78182f30aeb58ec8a121094b6cf806da062e2e18dccbe2f418364ef6d58f236a68959d1c7c69f23a8dae87cd504b721c27b62e3b0b81a9ccbf3016bd8bd70f7f62f4c215def8639d9d6fe960d7f09d92ee8d7ab2a9dec3b6d84f417288eda531ea671b9c32550272a365de89c3471276b5c219a4c890f768e889b9ce778a7f2d053d89c231926ad80113bdebf68928a4889900ddb1c05373fe3c471f66d2ad01cb14d2a50479db80d5963b33b85cff8f7d0b2f364d3fcdacccb85ba46080682a5a6a0918df84a7238ee5ef63e4ff490894dca84988c1652c008d71ada871fce8943f495d4b18d076daf07e78f8780691f1a7431b55b30702825b1ee60170ec3d85c507e76acfa8e52d84c469fcc48843ac544121e066b7f7501fbf6402a7572f94d5984733581b9afbf1127efeff3e8b5ac8c39ff41ea8954dccb327907210044ff96c470015646aee619a90cd7d41b04a5b99fe7895346a299f36835fbf6dcc47d4cd5410035e9b1c176ceae20c3708bb6c3f0ef9ecf050fede411232df9805b07e62c917644bc9de4fbb55ce0242ff6c9c601be72235fab884c7f46ea50a1566f3209daf226b1dc0e1a83c2d5e860f90a9833b41a96565634d7a53d57f7380de52dbc3555b60fb6637b4f06a99b319036d090efe0f49b4e03b4861fd63b2c06fb5dea0d379d5931cc86fe16c6cd806f6173f74012993701e82673583335ba3c5f05382dd18124cda753207f749af39a96aec25dd50bf657931ddcf9f81c4f4436cb59d5fba4eb4a070b3cfc3554bc73e631a0b21c23c89e3e9bfdbc990f842cfdc85e4161e7bd5ee89490f77fa5c278f28bea2bcd10e6c22cecaa6e1afffe9ed4f2e4e95d6da8aeed582ace293c9819e25061ca7c24940cdf193180ac77930db3ca33a58a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 32768 in

private theorem rhs0_eq : factorialTree 0 0 7 = rhs0 := by decide +kernel

private def rhs7 : ℕ := 0xa3fedffcde391b694045d58161a3fc2f3e8e19d75ff89a616f26f516a24d5ec6ddfe46aaa4b342644ef3c4827717d258668029b997382ffd7f0c50ea3f50c930636d955f908857102bdbca5f3aa544d840b5cb62db501a7509339cc86ab6269c4044feec90c0feb6a3736eb26c0029d5b53a12b22adb6f6e5694531b6cf2c65863c4d83e29a918627228611be88bb1f8c322fd6fa7bac5f3f37069e3958886c3b7e2d7dc0243be9d10104e7fb3cc6dca406475cdf109b133a8a5fa8be9500ec1299412ac93d402c559a7b808a5c0ad4a7a9cb37980d8dc552654212c96ebaad10e89d955b20defd4fc25085a859a1ae593597e02dff75942ed7a0b1eb7f1b59af4bdc595a0cbfadd5cddd064cd60bbed79a93e16a00a62281132c8215daf88ccab53e0fe5c61529401a579d93fc34e104e7b5783fc4e8ad2edcc02abe83cd61d3b4a193c19c2d56ba0c3f9a71580df82edf09f74057a92adda70dbab50178845a87451ff2786c221c5873f6a98e1fff76d7888ff52503dd7e1eacdc94494054f952b4bcdd19fcd5cbaf492166e2890a7191dc3722d29c9abea8edb01f7e142b3474682261bc52440f3e3aa9030c3598c194e4883b8fe394c5e41c82904dd6d8ea3ded3318ceb70e8853a3b6f002f4ac95156adf0ae3512036dd046829205a02a889b7aa590ad25142702b51d1c8a7551cd0fc225f0ce12d75b1b8206ca977e039649dffb5adcae891fbb258f03f485b63bcd6a6f8419da3b6cdf79eec78091f1393ce3a3288a2a3e88fe23dd15982993d774f743a75612fa0a694e751cd0467a16684d4a0ea18a951ca7ef1469ae380c36b3d1d22eb87d77df8d0b334e092541178d5cab68dc1df30eb2f31f0a1592bfc8b87f6768ac4ec484dea50e76b2b5e17689cb1ded1a01c1ef87876d55b54f770d0807dd7cfcd5a2d4a090ae37c214ec547fbabe5f8e85d882c9b74ac269381d3606ce4bb545560339459d65e97e6fe37d9531d2ab1185d248c355c6ecd1c8ca571b5e23d5f221480d8f56a5abbd3fec3a6829c668a031bb68d2d8f3dacab4c47fa7d032dc88d06e92e7f10c3538c61fe0577d38cc1eb22b0a5f0801df1be5473f3977a66daaa65fb9bb9899a61c7d5fa2ff8435dd08fbda703ac9bb90d5645e7be51eb876fb723d72efc97b5821dafde89e3958b0d6e99bc0110e7d2ad92c0ea59894a38f1f6d6af7681179a3cfe9fd79e363015b9979f5f13b0ac0b3c62f9ad117e4b8c8d2a92d85da71c9cf90b3f092e975385f87904145b5acaff8ec870590e92147730c9a02a657c8dd21163ab0d25d64b3c551498ba5f5a53d190bd70d48fb7ad97a3c0a5b50cae7d9e071488212459c3b340900eefe67a2ba4a84db846e6033b469a1c29da490235354b68ecd331e91a53081d9648b1c424452b09566c909886a9b5d8e4aff659a8ea2b2ae254e606c63af4533ebd2ec91

set_option maxRecDepth 32768 in

private theorem rhs7_eq : factorialTree 0 7 7 = rhs7 := by decide +kernel

private def rhs14 : ℕ := 0x4abc0fd4fdae48ea25f5b298921d5ce7e3f347616ddb3a5256567cae7c15caa0f0a25058ad36b8691e0fcb5100abdb5e851a731400d88fa2d04c1071bb98817c5bc6e440c396a5c1f239802b54d533aefc26121c748029254e0168263bdd0d909d4f2c0b5ae5595e15cc579c2b1062098ad27535ed0f6001525d06690249aaf4485e4fc7a43fed8c5382627c268406ef6a61d7d0d255849761e8b7193cf8d7d7cf2e27f96818c3e60a8301ad14a09bc8581d7fe1f46e45f7dceb042fe2f2eeaa191e9ed1576dc3447a72820d9d282aa58844d7e4c656255e6c74dbaa33af4e3a4ce6bc74109e2e6d67a864caa54973062de8b08cc3c27af5c1d50881fab0478886099fb3c915d0ab4c0ad2d2c3980702c53cbbfa00ef9bf9e207aa087b798a42b4a1c85a8bd47a1ead221ce4a98000852b899f3e9561da250cd98888b1e85ef367c7d8bfde94ec4b8dd33a6fe6247ffea1219c05cb7fc44ccd28a7c4fff54517183fcb826229341cfefe7cba30c5f14fa611e69511198413e9bf6c67dfadb728234d12ba1bc021c097d93ac7a2fc60929cd817852b67d08cda175596b05829ce28e50af1057dc67d08c071d2ddee97f193ef1585c7814255a33defbf01516fb0bfd162de032f259634c24dd79db894260a6c729afd115ecd8a409ae8927ac4f08fe708f26c3ef84a8c94ef7a95791ca71e456203075f07c9a9ab7a9cc8697a497355efad06914fd0b93e08bb3703e5289c22bf0be605789e19ce61e392b7c674aeedfe59c4f7b73c25699ef9b03895cea359dbcd979cb973ff62dd659d29c46f4966104931eb36880863b86cf73ddf7e0d5b538b3c88a66219ef5b1af

set_option maxRecDepth 32768 in

private theorem rhs14_eq : factorialTree 0 14 7 = rhs14 := by decide +kernel

private def rhs21 : ℕ := 0x1c4f6c1dfe9d6feb59fd451e3c338125b171486bcd45412cd477186dded528032fe9c8f851f7f93ba694c956b0b5484860fe6658d098120ba4abe3454c12a84f0f13fc13e60073250ab7c01b853e3ffcc407ef3ac8ded35405895a9e565a1e2670448b43fcce3ba666b988625214d407835bac42f20edac213d6133542d8b6e5d3a19e58b02aa6067f9953dc4d967236387e902cf9eca3660f335ba6f77ee154344145eb8d66d285c932836fbedf9bf02c72ad1adbf7951f1f4b14b785c09975cf06f8a56bf10ded54885b26e81908993fedc7f5dd52625632952c524d70c7fefbc8e8c45dea792c500bc8dff95eab0f836d11dc64ae168729a5c0ea78dceac7a39276a8903048489b2577f0b23aa5d09dcb011ef37f02b6ab198d24be6b787802ca1764efaef8278320558085b2c84bd33e3c164743ce225fda6a6d8decb3e8d3bdf4707df1e3c5bffa40482d09d15f6f7aa750a3fa7975fcc9a4dece0cef0cb12b75ee7e1f5c8a55fc1ab08574082fefaf333819b4cff7762184dc15fd82e93a725b48d26d72f1e9333790152a8beae464e9ba70273ea075690508d32b8f3f71014537cfda369263e32ad5fd

set_option maxRecDepth 32768 in

private theorem rhs21_eq : factorialTree 0 21 7 = rhs21 := by decide +kernel

private def rhs28 : ℕ := 0x14b5ac7563639df41fface474c9e6a622b03a0197a0b6192b548491af7260251720b4eb7b9466b43b441e0e1593182f83c8fcc7c42d54efb4596733c3a28a2b2903a50fe3f0de8f01d85867119dd39c5e316e4db33aaf28f8aae7e689aeb609552cb28ac6e04a22aae8623091eb43870a8575b67a7bef92762706c8879132eda209b43a9eed1b8186fd7e5784401bdc8afd23b00f7095c7a751eb4458fc5a2635b94443cb594a333a591a42f254b873eb9508fe75a85bbb5ca3b8bf4eae1029e873420639b3644f9d01301cbb6ceae00e1b5e06909938e6190595c178369d3fecc03e2f3e8e6737762d0c67b752f4752d511ae655bc53e7fa3a754aea0b3a428bf25a3a2994397209828fcf709d80eef86e9989fa5d0da9ee73c0b1084aaa83b9c9e1a96ea1af2e9027ff18b0202c216245a9dcba6417b0f62f1cec3d1f5b753d23eb653801bf8fc218a92c75

set_option maxRecDepth 32768 in

private theorem rhs28_eq : factorialTree 0 28 7 = rhs28 := by decide +kernel

private def rhs35 : ℕ := 0xbc3f0c4ed2598f082436bc143e6c0182e5b5d52366cd0345764d867b1a77cadbda387ce69e3140188d7557879b0c92ee8487c28bf8d44604440d57b667c5dc3e6dcf8b95a46c5239aeb47add368848eb9c85a6399bd76dfd670203ac725858852e128bfa18032d207e984a0f06d2e65a6c4d290777a02b0c355a7b85bda08fa54e1d9939b0cd51d96f2574661434bcff406aabbb316b10338f68a6dd8060c79abf1be4a51e5578c507acd45dc122b03b69ef128c04e7e4fd61c912f0209b27e9c6932cf7bd33fd446ece899c5ccba44ab707f51ff792a27414b57890a9e6fa3e1fca680653779b45cf6055385126177d9f138a2f42608b1bb4ac10f657cdf9a858cbdc4d5897e6fa632852d

set_option maxRecDepth 32768 in

private theorem rhs35_eq : factorialTree 0 35 7 = rhs35 := by decide +kernel

private def rhs42 : ℕ := 0xc0b27749ed6576c30e857668e8447d1c3fd0ebe743120f4663fd682f4c289b92b18f0a985e58cc351d98294bcf5592cf4dd7f003d392233a97d4c53bbf583f3f8c355d8218c0769bd8b560ff2e28a06dc1f3b623d60e98458909eb57abeaae7e8ed5607cee91971fb56e9785569ac9541499694981c73e24378b42f4fa29d35660fd86c8419ac832e28cd5b866a94e5c08da7d032a85bce1e93031c20a4c0560e2a3727ae7cb1324bdbc24065fcbb5e06c57788a3e1fef3deeaed8d85667e918978f8d692f341bf7326ece7d17fde773ed2aceb99dd246bbedfdf53f5836431c3eb47

set_option maxRecDepth 32768 in

private theorem rhs42_eq : factorialTree 0 42 7 = rhs42 := by decide +kernel

private def rhs49 : ℕ := 0x4468078ea3b2d9e32d6e3d947af5ea801672255facae75d0223deb7e0918487dcf33fb1ed70291918370bc738e5ee5de1ecf23c06a88962a1327bd88ca495a7899b08c8d9ae59dddd5bda9acce133ac66929bd25c633f7da7cb282adff78f057caa550133ab9b344c57e699efcd6129027d8f9d6ec30ff80938e71229d5c28c2044a1aa43e64e5c3a7261572471a07f519af2919f9989f0797fc7b5dee1cbc5e1fe46c0b483e4c47f106bbb0407acd5e959dec56f27cb86ae87684ac06126d9d8349479c5

set_option maxRecDepth 32768 in

private theorem rhs49_eq : factorialTree 0 49 7 = rhs49 := by decide +kernel

private def rhs56 : ℕ := 0xcfc47333697fbc9fb187d89764d5b93bec1c67cb31b00a9795d1803d39f749c401dc9e4f88083ca60650611a124e95e35c1376acb2673410a0c2cc01f9bcbcbfa47c19a542b8cd53ad3a6c21aaa3268028ea0704131759c4e5ddbff7c95743aa2d6c9849de82a621e3ff8a36cee9ae4d5f11d08cf8f4dfd0d758ff5e0d8c9f3f064e8f01bdd25be2e9386d13d49fbd72eab275d6d5421fccc99808e2d0bc20f4305697adc6c34bd5daa0577f

set_option maxRecDepth 32768 in

private theorem rhs56_eq : factorialTree 0 56 7 = rhs56 := by decide +kernel

private def rhs63 : ℕ := 0x1b605e69da31e48d2ba4cd2d78ccaf1c5622a49d5235a0e4bc48b85015f1fcad0acfe70bb97e7ce4dada83e22dbf27044db16ebb7bab012829f4c4ed9ecfb603fe9a1970053bcd30b57ab643e83f64859069e392875eecea86d531e48011e6ee39d0d7eea13a011bf2d3444f399d5fba45d220e13fcd75cc04eb4145bf45d2175effa256891768e0419d3a64e4782f0b97b2d82423e3e4b38b23

set_option maxRecDepth 32768 in

private theorem rhs63_eq : factorialTree 0 63 7 = rhs63 := by decide +kernel

private def rhs70 : ℕ := 0x18dc6ee8889cbf7592654212ab9cfaceec9b72031e6208c81fbab7d4c5cd734cd89109c071e2c811a2ea3e43dc16f8855d6b64ac1c1f6bfb2a1511816e1401d89d2ea06a7914a985c23cfb8f5a60692e67ff3e5860dcdbd5b815917a4629247b3b7996bd7b33d91fb55399970decbb3ca544ed92584c2b62167a13bff8b48d373afd310d1e140f9c0d

set_option maxRecDepth 32768 in

private theorem rhs70_eq : factorialTree 0 70 7 = rhs70 := by decide +kernel

private def rhs77 : ℕ := 0x134e5b2a54a77bbb8e4628d6a670ee7c9de4439d6479c6edd88f0bd9f87ce864bc791df3e9b6da222d8048dffd9e6bfc8e32e3630b02bc38fc6fad9c95db67cfd935bfc1750c56bb36695e17532b2bd6aef65a011c84f943c1f5e9e854ea8106d39efcbe7819cdeea1f30c508b938de98e8db44563183550b72fa3b9cd5

set_option maxRecDepth 32768 in

private theorem rhs77_eq : factorialTree 0 77 7 = rhs77 := by decide +kernel

private def rhs84 : ℕ := 0x3d0fdd8aebf5f769735987f5eba2bd26609099c23006e9bb4fbda23d46c2c492e50ba6ee8594c7003edac43a612f50b00d177e842dc9de29e95dc3198abc2a53c1912a241339f84cfe4526c7d02bc6d1dfc4387b0d03e898ef0ece0219400e711dd05050502344b279ccda93b8c89366edf4e7

set_option maxRecDepth 32768 in

private theorem rhs84_eq : factorialTree 0 84 7 = rhs84 := by decide +kernel

private def rhs91 : ℕ := 0x8f32f68ff27395d14675626124ff2d7fe225eab08d1b594957e4e6b0be426b2f0e97b4530bb0fd9d5c3595a39c45f69aad82a658a4ef6882e622c56794d9352143eccf5217a3738ebe58be5175a4c20ea20c53018842583d3e65455fa48223df0436bda5a9345d68efc13

set_option maxRecDepth 32768 in

private theorem rhs91_eq : factorialTree 0 91 7 = rhs91 := by decide +kernel

private def rhs98 : ℕ := 0x4f9fbe12f643000987f00f82c31a5a4374a9b3ba233638fada38b31295559e1d4813a01068551bdf3f0844b8eac2dacc8cf73b3c106ca1cbbaf96752a095cb17918e546ff04201b88a165c7e6795a87ade79aa3af7d2b8c83ab6d4e1d00287374b

set_option maxRecDepth 32768 in

private theorem rhs98_eq : factorialTree 0 98 7 = rhs98 := by decide +kernel

private def rhs105 : ℕ := 0x8f298c083a6b36e81be0b9c447d6ebe8d00d17f17ca474c27f2eae95cd74dba58bf7e16472fc566dde0ae43792182e1e32bec9d54a653b7ee49d47c05ec653b872ae89e9c74b9a4757759af180837b49691fd66ddb52f61661b7

set_option maxRecDepth 32768 in

private theorem rhs105_eq : factorialTree 0 105 7 = rhs105 := by decide +kernel

private def rhs112 : ℕ := 0xd056083a0201c79f6e86ad50c1fd73b3ed8a59c1c07838b99aeb4ba5e64c2e675aad9a5536f292970760442f3f769b4e03fffe6661df12072cc471f9cd1ac56af5fe0509bdc5efb7e0087fd2f240d53efcd06b517d

set_option maxRecDepth 32768 in

private theorem rhs112_eq : factorialTree 0 112 7 = rhs112 := by decide +kernel

private def rhs119 : ℕ := 0x1d1c18d5adbef3a20981002bae8fe34ec3417a0c59b2d3401a6c8e8df09cf1c51dffca616301d08c819c940fda2cda64e672dce277c3d50a24aeb4f67ca85c372f7fb08080865aae8841acec541d6ed2375

set_option maxRecDepth 32768 in

private theorem rhs119_eq : factorialTree 0 119 7 = rhs119 := by decide +kernel

private def rhs126 : ℕ := 0xab536a3a5fb398bfe08cfcc83275563f1262b30f1fe7b6325da47609474c49b5db15ca4e32465ba5797977cd05c997d5a9876b3f7cb6ad06dec37b1e9d4dd9648c4cf2232d0462da300233

set_option maxRecDepth 32768 in

private theorem rhs126_eq : factorialTree 0 126 7 = rhs126 := by decide +kernel

private def rhs133 : ℕ := 0x126a3f5b6728f0eb1b731f58e822a8c475dd76e6595f8a02251c4a004ca21674885ccc4cf066aee72dd1bbf3b0078ff6749e2dc04a27acfc440ee762d875205087447c436d2fc1f81

set_option maxRecDepth 32768 in

private theorem rhs133_eq : factorialTree 0 133 7 = rhs133 := by decide +kernel

private def rhs140 : ℕ := 0x796528dd64b555ff67cf2653cbc581439ed9c21932b5a0066aa9727bab10b74fbfcfda31918b9d1390611fe9742decc34b557ddc19d1a7139584da22185b1df22a90afa1

set_option maxRecDepth 32768 in

private theorem rhs140_eq : factorialTree 0 140 7 = rhs140 := by decide +kernel

private def rhs147 : ℕ := 0xf0ef42ce84a5c5618d4514c950065910f1d67778794b1e509112502c36f239dd1bcaed2fd02476fc890d2b6b99350b93985f4356000d8f8276187c42c5b3161

set_option maxRecDepth 32768 in

private theorem rhs147_eq : factorialTree 0 147 7 = rhs147 := by decide +kernel

private def rhs154 : ℕ := 0x7e16980bac8b43d6a5de5d079a3094cc746d54c049db19cd39c0b8ed8867fe9ed9bd65463d8fb0353c460a7ad7e6d51c82ddadb97c979aa78c6d92e75

set_option maxRecDepth 32768 in

private theorem rhs154_eq : factorialTree 0 154 7 = rhs154 := by decide +kernel

private def rhs161 : ℕ := 0x65ed645d0116fed001925263c2ced6af84d7b805115f67e3fd816d87b5f625f515b025942cc74d5677bac138c86088ae4df47406982c62dc75e1afdc91

set_option maxRecDepth 32768 in

private theorem rhs161_eq : factorialTree 0 161 7 = rhs161 := by decide +kernel

private def rhs168 : ℕ := 0xfb02bca02f77ae4b34bd38504110652d46ec037ed789d376422e4861f1d869e55fa522eb447999271fa3ef2ce95fc2ebd7052f589

set_option maxRecDepth 32768 in

private theorem rhs168_eq : factorialTree 0 168 7 = rhs168 := by decide +kernel

private def rhs175 : ℕ := 0x5aac1fc6ba73c72c13524daff97daf784be95d1735a4e5158ea97b1a8fbdd61ab0d06c1b5fa52b83e556918545eb75e20bded67301

set_option maxRecDepth 32768 in

private theorem rhs175_eq : factorialTree 0 175 7 = rhs175 := by decide +kernel

private def rhs182 : ℕ := 0x1da8df573a888c2ff656ed0eb25065e127b580543fa9762a370f7c53875cdb5016c087b40b47711a0cc5216fc10322508db523a2fe1

set_option maxRecDepth 32768 in

private theorem rhs182_eq : factorialTree 0 182 7 = rhs182 := by decide +kernel

private def rhs189 : ℕ := 0x9e1fb773f413b3830d3ecc50dd3375a6086567d01cd6229a568fa4df8fff1fe9b16e95cb83578a43bd6f6995438ca6235

set_option maxRecDepth 32768 in

private theorem rhs189_eq : factorialTree 0 189 7 = rhs189 := by decide +kernel

private def rhs196 : ℕ := 0x77ef37a1e4a69897d64998cd27a146f6533c9f258d8ac3a1343bf67e51100f6f1a0eb5e004398697af44affb35

set_option maxRecDepth 32768 in

private theorem rhs196_eq : factorialTree 0 196 7 = rhs196 := by decide +kernel

private def rhs203 : ℕ := 0x21c6774e5692140ad91a10002444a90f37bbac328659ccccb6534601a2042a30e9e7a0edb48acaffd531f4e7e69

set_option maxRecDepth 32768 in

private theorem rhs203_eq : factorialTree 0 203 7 = rhs203 := by decide +kernel

private def rhs210 : ℕ := 0x583a109324aa039d20fdb210dbb4462ac3d2b61c82eba0ba3dfab428f0f9c3abd2e3f9c79290aa82890de750ed1

set_option maxRecDepth 32768 in

private theorem rhs210_eq : factorialTree 0 210 7 = rhs210 := by decide +kernel

private def rhs217 : ℕ := 0x4fabf31460ed3184444b4a96f37445e81bb6a64297e46418ff03662b055c3f27d91969b7560034261b03b8b62af4e5101

set_option maxRecDepth 32768 in

private theorem rhs217_eq : factorialTree 0 217 8 = rhs217 := by decide +kernel

private def rhs225 : ℕ := 0x3b81003600f778fc34c50c629cb93b114a62a82752d36751fd3c671fe29a1f23e8fbeda541

set_option maxRecDepth 32768 in

private theorem rhs225_eq : factorialTree 0 225 7 = rhs225 := by decide +kernel

private def rhs232 : ℕ := 0x8416abdc741ea941b13e195597c401f58f3df4d1b1530d6bf6a78cb64e7954f655cb5b2471

set_option maxRecDepth 32768 in

private theorem rhs232_eq : factorialTree 0 232 7 = rhs232 := by decide +kernel

private def rhs239 : ℕ := 0x15b6c67e13e3d304341e871369ae74387ea156d77d9e9b930dbac4a4f3ba1fa3cb048461131

set_option maxRecDepth 32768 in

private theorem rhs239_eq : factorialTree 0 239 7 = rhs239 := by decide +kernel

private def rhs246 : ℕ := 0x33590fda0e13e5ea633beac0e050eaf443f1608a7d153e46c3b07ad638423011097493b94f1

set_option maxRecDepth 32768 in

private theorem rhs246_eq : factorialTree 0 246 7 = rhs246 := by decide +kernel

private def rhs253 : ℕ := 0x669a33f1a8e41b5bd881200f29985ff99fb863aacf6dedd444504666163adc5b59b33c54631

set_option maxRecDepth 32768 in

private theorem rhs253_eq : factorialTree 0 253 7 = rhs253 := by decide +kernel

private def rhs260 : ℕ := 0x116eac02a3b97a8ac257f3aced47ddd686208ac5876c7398c88b786b168e5d3e8b31114b51f1

set_option maxRecDepth 32768 in

private theorem rhs260_eq : factorialTree 0 260 7 = rhs260 := by decide +kernel

private def rhs267 : ℕ := 0xe692e5c95259084273f149988b30129db7f5f1233a323af042355e1e875af74ac1e977

set_option maxRecDepth 32768 in

private theorem rhs267_eq : factorialTree 0 267 7 = rhs267 := by decide +kernel

private def rhs274 : ℕ := 0x81a6da3aae83dbaeaed32677fe10a06e324b90e59cb000bad8ee21825

set_option maxRecDepth 32768 in

private theorem rhs274_eq : factorialTree 0 274 7 = rhs274 := by decide +kernel

private def rhs281 : ℕ := 0x1120288fffb5aed95ed35e7bed6c1c7c34805f3e900e24494f062e40c5

set_option maxRecDepth 32768 in

private theorem rhs281_eq : factorialTree 0 281 7 = rhs281 := by decide +kernel

private def rhs288 : ℕ := 0x1cc52bf2750065057f887603d72f3773a013864b4351c47d5ef8e5ea97

set_option maxRecDepth 32768 in

private theorem rhs288_eq : factorialTree 0 288 7 = rhs288 := by decide +kernel

private def rhs295 : ℕ := 0x3c0acde513fba3890c2ad9874883ebeb8b8f4e019b6b0bb25319d63083

set_option maxRecDepth 32768 in

private theorem rhs295_eq : factorialTree 0 295 7 = rhs295 := by decide +kernel

private def rhs302 : ℕ := 0x5db52a53cf73b42460b69e5adb4223af1693420fd08a9e501daa554327

set_option maxRecDepth 32768 in

private theorem rhs302_eq : factorialTree 0 302 7 = rhs302 := by decide +kernel

private def rhs309 : ℕ := 0xa87573aaed6038a437576479ed77ca7364bdca12d1407bda42fe7deaf3

set_option maxRecDepth 32768 in

private theorem rhs309_eq : factorialTree 0 309 7 = rhs309 := by decide +kernel

private def rhs316 : ℕ := 0x11048bed25fa24b37ac75ab8cd52d19f27e15d24393dc81ff3c757975eb

set_option maxRecDepth 32768 in

private theorem rhs316_eq : factorialTree 0 316 7 = rhs316 := by decide +kernel

private def rhs323 : ℕ := 0x1d9d10e8dcba55d7d31a6788b3e2db84cec35dcb69367ec46d338ec34b5

set_option maxRecDepth 32768 in

private theorem rhs323_eq : factorialTree 0 323 7 = rhs323 := by decide +kernel

private def rhs330 : ℕ := 0x37e74de7085fcad1ab863b0dfe033e7e5e1c5f866abeb48b8ba87a25ed9

set_option maxRecDepth 32768 in

private theorem rhs330_eq : factorialTree 0 330 7 = rhs330 := by decide +kernel

private def rhs337 : ℕ := 0x55cd76f6ef8188e9b2d1326548b86fe618dea9f6e6eb30d622969e00e31

set_option maxRecDepth 32768 in

private theorem rhs337_eq : factorialTree 0 337 7 = rhs337 := by decide +kernel

private def rhs344 : ℕ := 0xf7b299639cde0ec319d6bb41221c8731e460d8751d

set_option maxRecDepth 32768 in

private theorem rhs344_eq : factorialTree 0 344 7 = rhs344 := by decide +kernel

private def rhs351 : ℕ := 0x22d639df2af685e783c59a3ec29376f2077ad539

set_option maxRecDepth 32768 in

private theorem rhs351_eq : factorialTree 0 351 7 = rhs351 := by decide +kernel

private def rhs358 : ℕ := 0x2ed886a2c4bdeef134f14b4cd66078f2280c3ed9

set_option maxRecDepth 32768 in

private theorem rhs358_eq : factorialTree 0 358 7 = rhs358 := by decide +kernel

private def rhs365 : ℕ := 0x45e3a958d9288b585c38c65a0d27526446276879

set_option maxRecDepth 32768 in

private theorem rhs365_eq : factorialTree 0 365 7 = rhs365 := by decide +kernel

private def rhs372 : ℕ := 0x62f564c26fbe1a4a2d808bbe597fac8fd55c4ed9

set_option maxRecDepth 32768 in

private theorem rhs372_eq : factorialTree 0 372 7 = rhs372 := by decide +kernel

private def rhs379 : ℕ := 0x8db1dd5ccf9ba7197f5d1f4f18edc95754b4be51

set_option maxRecDepth 32768 in

private theorem rhs379_eq : factorialTree 0 379 7 = rhs379 := by decide +kernel

private def rhs386 : ℕ := 0xb1cbc5504571585cd4fb0413ab1e02a5120890c1

set_option maxRecDepth 32768 in

private theorem rhs386_eq : factorialTree 0 386 7 = rhs386 := by decide +kernel

private def rhs393 : ℕ := 0xd638aa5f12f1c4ad0f73f00e3123923642c08fa9

set_option maxRecDepth 32768 in

private theorem rhs393_eq : factorialTree 0 393 7 = rhs393 := by decide +kernel

private def rhs400 : ℕ := 0x118c9057284adb4c8632cabc9b59dc6c4be31efc9

set_option maxRecDepth 32768 in

private theorem rhs400_eq : factorialTree 0 400 7 = rhs400 := by decide +kernel

private def rhs407 : ℕ := 0x16c22b9e4feb0da80b8b5730bef33bbeb9c822b89

set_option maxRecDepth 32768 in

private theorem rhs407_eq : factorialTree 0 407 7 = rhs407 := by decide +kernel

private def rhs414 : ℕ := 0x1e3e570b6df8ce1c72f88acc8997e29fb012a27e1

set_option maxRecDepth 32768 in

private theorem rhs414_eq : factorialTree 0 414 7 = rhs414 := by decide +kernel

private def rhs421 : ℕ := 0x28ad5f1424303f901c688c0e2079c12e01093ca61

set_option maxRecDepth 32768 in

private theorem rhs421_eq : factorialTree 0 421 7 = rhs421 := by decide +kernel

private def rhs428 : ℕ := 0x36841cf9bdd637febc472349ef367f01a0afde781

set_option maxRecDepth 32768 in

private theorem rhs428_eq : factorialTree 0 428 7 = rhs428 := by decide +kernel

private def rhs435 : ℕ := 0x47527ca9ac544db90c912751c73b64ea4a48090e9

set_option maxRecDepth 32768 in

private theorem rhs435_eq : factorialTree 0 435 7 = rhs435 := by decide +kernel

private def rhs442 : ℕ := 0x3bf91773b6b90b02b4e6ab74fb45b3ecd370d02f7f7e659

set_option maxRecDepth 32768 in

private theorem rhs442_eq : factorialTree 0 442 8 = rhs442 := by decide +kernel

private def rhs450 : ℕ := 0x85e8d4ead299ce6fb4eec7d4c0aee5a9482a98671

set_option maxRecDepth 32768 in

private theorem rhs450_eq : factorialTree 0 450 7 = rhs450 := by decide +kernel

private def rhs457 : ℕ := 0xaf0ae7a2e3c378995c000f17f8e1ace68a9e737b9

set_option maxRecDepth 32768 in

private theorem rhs457_eq : factorialTree 0 457 7 = rhs457 := by decide +kernel

private def rhs464 : ℕ := 0xdba9b485f782dd799c5e66a604da78bfd3cb33929

set_option maxRecDepth 32768 in

private theorem rhs464_eq : factorialTree 0 464 7 = rhs464 := by decide +kernel

private def rhs471 : ℕ := 0x10ae4be159441e26a10747e371b1bdab6717ea5091

set_option maxRecDepth 32768 in

private theorem rhs471_eq : factorialTree 0 471 7 = rhs471 := by decide +kernel

private def rhs478 : ℕ := 0x16444f3daf4c9f497110b0cca9ad107211b9e8ef61

set_option maxRecDepth 32768 in

private theorem rhs478_eq : factorialTree 0 478 7 = rhs478 := by decide +kernel

private def rhs485 : ℕ := 0x2c3270637305db56d1dbd6f6bf8fe741d

set_option maxRecDepth 32768 in

private theorem rhs485_eq : factorialTree 0 485 7 = rhs485 := by decide +kernel

private def rhs492 : ℕ := 0x5cda533a81b3829c81dab

set_option maxRecDepth 32768 in

private theorem rhs492_eq : factorialTree 0 492 7 = rhs492 := by decide +kernel

private def rhs499 : ℕ := 0x66b3d8f3b7e81be9afedb

set_option maxRecDepth 32768 in

private theorem rhs499_eq : factorialTree 0 499 7 = rhs499 := by decide +kernel

private def rhs506 : ℕ := 0x71cfac99b659aa90c459b

set_option maxRecDepth 32768 in

private theorem rhs506_eq : factorialTree 0 506 7 = rhs506 := by decide +kernel

private def rhs513 : ℕ := 0x7e592173d78790cf95c67

set_option maxRecDepth 32768 in

private theorem rhs513_eq : factorialTree 0 513 7 = rhs513 := by decide +kernel

private def rhs520 : ℕ := 0x8d63d53e856a5073964db

set_option maxRecDepth 32768 in

private theorem rhs520_eq : factorialTree 0 520 7 = rhs520 := by decide +kernel

private def rhs527 : ℕ := 0x9e86e6629af05efe39f59

set_option maxRecDepth 32768 in

private theorem rhs527_eq : factorialTree 0 527 7 = rhs527 := by decide +kernel

private def rhs534 : ℕ := 0xb0234956422517faa6d8b

set_option maxRecDepth 32768 in

private theorem rhs534_eq : factorialTree 0 534 7 = rhs534 := by decide +kernel

private def rhs541 : ℕ := 0xbf940f5503a064ba31ccf

set_option maxRecDepth 32768 in

private theorem rhs541_eq : factorialTree 0 541 7 = rhs541 := by decide +kernel

private def rhs548 : ℕ := 0xd8c625ac172ba09243761

set_option maxRecDepth 32768 in

private theorem rhs548_eq : factorialTree 0 548 7 = rhs548 := by decide +kernel

private def rhs555 : ℕ := 0xecedf50c68d3796414dcb

set_option maxRecDepth 32768 in

private theorem rhs555_eq : factorialTree 0 555 7 = rhs555 := by decide +kernel

private def rhs562 : ℕ := 0x10700ec6e79c0d3da7ca71

set_option maxRecDepth 32768 in

private theorem rhs562_eq : factorialTree 0 562 7 = rhs562 := by decide +kernel

private def rhs569 : ℕ := 0x122a2c055eef961c28ef03

set_option maxRecDepth 32768 in

private theorem rhs569_eq : factorialTree 0 569 7 = rhs569 := by decide +kernel

private def rhs576 : ℕ := 0x142710246ec4a110b36e0f

set_option maxRecDepth 32768 in

private theorem rhs576_eq : factorialTree 0 576 7 = rhs576 := by decide +kernel

private def rhs583 : ℕ := 0x159ff0ce130d33a97a79e3

set_option maxRecDepth 32768 in

private theorem rhs583_eq : factorialTree 0 583 7 = rhs583 := by decide +kernel

private def rhs590 : ℕ := 0x1859bab201370e949a7ee3

set_option maxRecDepth 32768 in

private theorem rhs590_eq : factorialTree 0 590 7 = rhs590 := by decide +kernel

private def rhs597 : ℕ := 0x1b31399900ffcb7669cf9f

set_option maxRecDepth 32768 in

private theorem rhs597_eq : factorialTree 0 597 7 = rhs597 := by decide +kernel

private def rhs604 : ℕ := 0x1dcaac1c9c5544508c5201

set_option maxRecDepth 32768 in

private theorem rhs604_eq : factorialTree 0 604 7 = rhs604 := by decide +kernel

private def rhs611 : ℕ := 0x2083e0630dd5c8ef686ebf

set_option maxRecDepth 32768 in

private theorem rhs611_eq : factorialTree 0 611 7 = rhs611 := by decide +kernel

private def rhs618 : ℕ := 0x240a136585d52af0bae111

set_option maxRecDepth 32768 in

private theorem rhs618_eq : factorialTree 0 618 7 = rhs618 := by decide +kernel

private def rhs625 : ℕ := 0x2717c16b60ff4c72713861

set_option maxRecDepth 32768 in

private theorem rhs625_eq : factorialTree 0 625 7 = rhs625 := by decide +kernel

private def rhs632 : ℕ := 0x2a9d2a637ad4f5aefb4c25

set_option maxRecDepth 32768 in

private theorem rhs632_eq : factorialTree 0 632 7 = rhs632 := by decide +kernel

private def rhs639 : ℕ := 0x2f2b939228a50ccc676eaf

set_option maxRecDepth 32768 in

private theorem rhs639_eq : factorialTree 0 639 7 = rhs639 := by decide +kernel

private def rhs646 : ℕ := 0x335d296cb3fad599e5ef8d

set_option maxRecDepth 32768 in

private theorem rhs646_eq : factorialTree 0 646 7 = rhs646 := by decide +kernel

private def rhs653 : ℕ := 0x397fc7e2237e66a18ca423

set_option maxRecDepth 32768 in

private theorem rhs653_eq : factorialTree 0 653 7 = rhs653 := by decide +kernel

private def rhs660 : ℕ := 0x3d6c06a52200e9cb6abab5

set_option maxRecDepth 32768 in

private theorem rhs660_eq : factorialTree 0 660 7 = rhs660 := by decide +kernel

private def rhs667 : ℕ := 0x50716efba45c23d233e06e2fb

set_option maxRecDepth 32768 in

private theorem rhs667_eq : factorialTree 0 667 8 = rhs667 := by decide +kernel

private def rhs675 : ℕ := 0x4824e3ce63f71d4911de8d

set_option maxRecDepth 32768 in

private theorem rhs675_eq : factorialTree 0 675 7 = rhs675 := by decide +kernel

private def rhs682 : ℕ := 0x4e5a501bda51fe93e14bcb

set_option maxRecDepth 32768 in

private theorem rhs682_eq : factorialTree 0 682 7 = rhs682 := by decide +kernel

private def rhs689 : ℕ := 0x561ab4edcca470b26da57f

set_option maxRecDepth 32768 in

private theorem rhs689_eq : factorialTree 0 689 7 = rhs689 := by decide +kernel

private def rhs696 : ℕ := 0x5e1bc094c14aff11ba8cc1

set_option maxRecDepth 32768 in

private theorem rhs696_eq : factorialTree 0 696 7 = rhs696 := by decide +kernel

private def rhs703 : ℕ := 0x6764eb083465b95e0f06e1

set_option maxRecDepth 32768 in

private theorem rhs703_eq : factorialTree 0 703 7 = rhs703 := by decide +kernel

private def rhs710 : ℕ := 0x7061c2ade26b5ae45d7211

set_option maxRecDepth 32768 in

private theorem rhs710_eq : factorialTree 0 710 7 = rhs710 := by decide +kernel

private def rhs717 : ℕ := 0x77271ed4da6b095d101af3

set_option maxRecDepth 32768 in

private theorem rhs717_eq : factorialTree 0 717 7 = rhs717 := by decide +kernel

private def rhs724 : ℕ := 0x7f555b920e528364222e7b

set_option maxRecDepth 32768 in

private theorem rhs724_eq : factorialTree 0 724 7 = rhs724 := by decide +kernel

private def rhs731 : ℕ := 0x88f7fabd30ee4f211e862b

set_option maxRecDepth 32768 in

private theorem rhs731_eq : factorialTree 0 731 7 = rhs731 := by decide +kernel

private def rhs738 : ℕ := 0x96fc4194baca380e4cd601

set_option maxRecDepth 32768 in

private theorem rhs738_eq : factorialTree 0 738 7 = rhs738 := by decide +kernel

private def rhs745 : ℕ := 0x9f06500b06184d7d89bd43

set_option maxRecDepth 32768 in

private theorem rhs745_eq : factorialTree 0 745 7 = rhs745 := by decide +kernel

private def rhs752 : ℕ := 0xabdc7a653d890489bcd75f

set_option maxRecDepth 32768 in

private theorem rhs752_eq : factorialTree 0 752 7 = rhs752 := by decide +kernel

private def rhs759 : ℕ := 0xb9c6b3768e375f3a1091c5

set_option maxRecDepth 32768 in

private theorem rhs759_eq : factorialTree 0 759 7 = rhs759 := by decide +kernel

private def rhs766 : ℕ := 0xc38343ebefef69f3564f53

set_option maxRecDepth 32768 in

private theorem rhs766_eq : factorialTree 0 766 7 = rhs766 := by decide +kernel

private def rhs773 : ℕ := 0xcf8fffad4cce8268516037

set_option maxRecDepth 32768 in

private theorem rhs773_eq : factorialTree 0 773 7 = rhs773 := by decide +kernel

private def rhs780 : ℕ := 0x155e31b2055ba9427b485f7099

set_option maxRecDepth 32768 in

private theorem rhs780_eq : factorialTree 0 780 8 = rhs780 := by decide +kernel

private def rhs788 : ℕ := 0xfb8284ee115b97c82ec2b5

set_option maxRecDepth 32768 in

private theorem rhs788_eq : factorialTree 0 788 7 = rhs788 := by decide +kernel

private def rhs795 : ℕ := 0x10c4ae6dde3693a1d6ff17b

set_option maxRecDepth 32768 in

private theorem rhs795_eq : factorialTree 0 795 7 = rhs795 := by decide +kernel

private def rhs802 : ℕ := 0x1218ef0675131770acfd1ad

set_option maxRecDepth 32768 in

private theorem rhs802_eq : factorialTree 0 802 7 = rhs802 := by decide +kernel

private def rhs809 : ℕ := 0x1347c279b0e661c3d21f0a3

set_option maxRecDepth 32768 in

private theorem rhs809_eq : factorialTree 0 809 7 = rhs809 := by decide +kernel

private def rhs816 : ℕ := 0x1469844aae9d1f42dd4b105

set_option maxRecDepth 32768 in

private theorem rhs816_eq : factorialTree 0 816 7 = rhs816 := by decide +kernel

private def rhs823 : ℕ := 0x1584dc4532e0d3c5836e65f

set_option maxRecDepth 32768 in

private theorem rhs823_eq : factorialTree 0 823 7 = rhs823 := by decide +kernel

private def rhs830 : ℕ := 0x16dc56a621134956efa6a21

set_option maxRecDepth 32768 in

private theorem rhs830_eq : factorialTree 0 830 7 = rhs830 := by decide +kernel

private def rhs837 : ℕ := 0x19034fbe20ea1c5048bac75

set_option maxRecDepth 32768 in

private theorem rhs837_eq : factorialTree 0 837 7 = rhs837 := by decide +kernel

private def rhs844 : ℕ := 0x1b129bf6eae21cd76f79f85

set_option maxRecDepth 32768 in

private theorem rhs844_eq : factorialTree 0 844 7 = rhs844 := by decide +kernel

private def rhs851 : ℕ := 0x1cdeb268ebd439203f8ebe5

set_option maxRecDepth 32768 in

private theorem rhs851_eq : factorialTree 0 851 7 = rhs851 := by decide +kernel

private def rhs858 : ℕ := 0x1edaa8d7afd6b784a41b57b

set_option maxRecDepth 32768 in

private theorem rhs858_eq : factorialTree 0 858 7 = rhs858 := by decide +kernel

private def rhs865 : ℕ := 0x20c44c70dde7c0111ee84ef

set_option maxRecDepth 32768 in

private theorem rhs865_eq : factorialTree 0 865 7 = rhs865 := by decide +kernel

private def rhs872 : ℕ := 0x22ff4348233b9a8393da801

set_option maxRecDepth 32768 in

private theorem rhs872_eq : factorialTree 0 872 7 = rhs872 := by decide +kernel

private def rhs879 : ℕ := 0x24f1d021a86f516eb738397

set_option maxRecDepth 32768 in

private theorem rhs879_eq : factorialTree 0 879 7 = rhs879 := by decide +kernel

private def rhs886 : ℕ := 0x278ff0334982e6509c3e2fb

set_option maxRecDepth 32768 in

private theorem rhs886_eq : factorialTree 0 886 7 = rhs886 := by decide +kernel

private def rhs893 : ℕ := 0x473226430d58a9f4b7889448e1

set_option maxRecDepth 32768 in

private theorem rhs893_eq : factorialTree 0 893 8 = rhs893 := by decide +kernel

private def rhsProduct : ℕ := (((((((rhs0 * rhs7) * (rhs14 * rhs21)) * ((rhs28 * rhs35) * (rhs42 * rhs49))) * (((rhs56 * rhs63) * (rhs70 * rhs77)) * ((rhs84 * rhs91) * (rhs98 * rhs105)))) * ((((rhs112 * rhs119) * (rhs126 * rhs133)) * ((rhs140 * rhs147) * (rhs154 * rhs161))) * (((rhs168 * rhs175) * (rhs182 * rhs189)) * ((rhs196 * rhs203) * (rhs210 * rhs217))))) * (((((rhs225 * rhs232) * (rhs239 * rhs246)) * ((rhs253 * rhs260) * (rhs267 * rhs274))) * (((rhs281 * rhs288) * (rhs295 * rhs302)) * ((rhs309 * rhs316) * (rhs323 * rhs330)))) * ((((rhs337 * rhs344) * (rhs351 * rhs358)) * ((rhs365 * rhs372) * (rhs379 * rhs386))) * (((rhs393 * rhs400) * (rhs407 * rhs414)) * ((rhs421 * rhs428) * (rhs435 * rhs442)))))) * ((((((rhs450 * rhs457) * (rhs464 * rhs471)) * ((rhs478 * rhs485) * (rhs492 * rhs499))) * (((rhs506 * rhs513) * (rhs520 * rhs527)) * ((rhs534 * rhs541) * (rhs548 * rhs555)))) * ((((rhs562 * rhs569) * (rhs576 * rhs583)) * ((rhs590 * rhs597) * (rhs604 * rhs611))) * (((rhs618 * rhs625) * (rhs632 * rhs639)) * ((rhs646 * rhs653) * (rhs660 * rhs667))))) * (((((rhs675 * rhs682) * (rhs689 * rhs696)) * ((rhs703 * rhs710) * (rhs717 * rhs724))) * (((rhs731 * rhs738) * (rhs745 * rhs752)) * ((rhs759 * rhs766) * (rhs773 * rhs780)))) * ((((rhs788 * rhs795) * (rhs802 * rhs809)) * ((rhs816 * rhs823) * (rhs830 * rhs837))) * (((rhs844 * rhs851) * (rhs858 * rhs865)) * ((rhs872 * rhs879) * (rhs886 * rhs893)))))))

set_option maxRecDepth 32768 in

private theorem rhsProof : factorialTree 7 0 901 = rhsProduct :=
  (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs0_eq rhs7_eq) (congrArg₂ Nat.mul rhs14_eq rhs21_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs28_eq rhs35_eq) (congrArg₂ Nat.mul rhs42_eq rhs49_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs56_eq rhs63_eq) (congrArg₂ Nat.mul rhs70_eq rhs77_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs84_eq rhs91_eq) (congrArg₂ Nat.mul rhs98_eq rhs105_eq)))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs112_eq rhs119_eq) (congrArg₂ Nat.mul rhs126_eq rhs133_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs140_eq rhs147_eq) (congrArg₂ Nat.mul rhs154_eq rhs161_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs168_eq rhs175_eq) (congrArg₂ Nat.mul rhs182_eq rhs189_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs196_eq rhs203_eq) (congrArg₂ Nat.mul rhs210_eq rhs217_eq))))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs225_eq rhs232_eq) (congrArg₂ Nat.mul rhs239_eq rhs246_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs253_eq rhs260_eq) (congrArg₂ Nat.mul rhs267_eq rhs274_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs281_eq rhs288_eq) (congrArg₂ Nat.mul rhs295_eq rhs302_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs309_eq rhs316_eq) (congrArg₂ Nat.mul rhs323_eq rhs330_eq)))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs337_eq rhs344_eq) (congrArg₂ Nat.mul rhs351_eq rhs358_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs365_eq rhs372_eq) (congrArg₂ Nat.mul rhs379_eq rhs386_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs393_eq rhs400_eq) (congrArg₂ Nat.mul rhs407_eq rhs414_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs421_eq rhs428_eq) (congrArg₂ Nat.mul rhs435_eq rhs442_eq)))))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs450_eq rhs457_eq) (congrArg₂ Nat.mul rhs464_eq rhs471_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs478_eq rhs485_eq) (congrArg₂ Nat.mul rhs492_eq rhs499_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs506_eq rhs513_eq) (congrArg₂ Nat.mul rhs520_eq rhs527_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs534_eq rhs541_eq) (congrArg₂ Nat.mul rhs548_eq rhs555_eq)))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs562_eq rhs569_eq) (congrArg₂ Nat.mul rhs576_eq rhs583_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs590_eq rhs597_eq) (congrArg₂ Nat.mul rhs604_eq rhs611_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs618_eq rhs625_eq) (congrArg₂ Nat.mul rhs632_eq rhs639_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs646_eq rhs653_eq) (congrArg₂ Nat.mul rhs660_eq rhs667_eq))))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs675_eq rhs682_eq) (congrArg₂ Nat.mul rhs689_eq rhs696_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs703_eq rhs710_eq) (congrArg₂ Nat.mul rhs717_eq rhs724_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs731_eq rhs738_eq) (congrArg₂ Nat.mul rhs745_eq rhs752_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs759_eq rhs766_eq) (congrArg₂ Nat.mul rhs773_eq rhs780_eq)))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs788_eq rhs795_eq) (congrArg₂ Nat.mul rhs802_eq rhs809_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs816_eq rhs823_eq) (congrArg₂ Nat.mul rhs830_eq rhs837_eq))) (congrArg₂ Nat.mul (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs844_eq rhs851_eq) (congrArg₂ Nat.mul rhs858_eq rhs865_eq)) (congrArg₂ Nat.mul (congrArg₂ Nat.mul rhs872_eq rhs879_eq) (congrArg₂ Nat.mul rhs886_eq rhs893_eq)))))))

set_option maxRecDepth 32768 in
private theorem products_match : lhsProduct = rhsProduct := by decide +kernel

private theorem factorial_certificate :
    W84Factorial.interval 9 1 7001 = factorialTree 7 0 901 :=
  lhsProof.trans (products_match.trans rhsProof.symm)

private theorem leaf_hit {p : ℕ} (hp : p.Prime) (start : ℕ) (n : ℕ)
    (hd : p ∣ factorLeaf start n) :
    ∃ j, start ≤ j ∧ j < start+n ∧ p ∣ primeAt j := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one hd)
  | succ k ih =>
    rw [factorLeaf, tablePow_eq] at hd
    rcases hp.dvd_mul.mp hd with left | right
    · obtain ⟨j,hj,ht,hp'⟩ := ih left
      exact ⟨j,hj,by omega,hp'⟩
    · exact ⟨start+k,by omega,by omega,hp.dvd_of_dvd_pow right⟩

private theorem tree_hit {p : ℕ} (hp : p.Prime) (d start n : ℕ)
    (hd : p ∣ factorialTree d start n) :
    ∃ j, start ≤ j ∧ j < start+n ∧ p ∣ primeAt j := by
  induction d generalizing start n with
  | zero => exact leaf_hit hp start n hd
  | succ d ih =>
    change p ∣ factorialTree d start (n/2) * factorialTree d (start+n/2) (n-n/2) at hd
    rcases hp.dvd_mul.mp hd with left | right
    · obtain ⟨j,hj,ht,hp'⟩ := ih start (n/2) left
      exact ⟨j,hj,by omega,hp'⟩
    · obtain ⟨j,hj,ht,hp'⟩ := ih (start+n/2) (n-n/2) right
      exact ⟨j,by omega,by omega,hp'⟩

theorem factorial_contains {p : ℕ} (hp : p.Prime) (hcap : p ≤ 7001)
    (hrows : ∀ j < 901, (primeAt j).Prime) :
    ∃ j < 901, primeAt j = p := by
  have hd := Nat.dvd_factorial hp.pos hcap
  rw [←W84Factorial.full, factorial_certificate] at hd
  obtain ⟨j,_,hj,hfactor⟩ := tree_hit hp 7 0 901 hd
  have hj' : j < 901 := by simpa using hj
  rcases (Nat.dvd_prime (hrows j hj')).mp hfactor with h1 | hEq
  · exact False.elim (hp.ne_one h1)
  · exact ⟨j,hj',hEq.symm⟩

end W9061584.Search
end

section
namespace W9061584.Search

theorem table_size : primes.size = 901 := by decide +kernel

theorem primeAt_prime {i : ℕ} (hi : i < primes.size) : (primeAt i).Prime := by
  rw [table_size] at hi
  have h := prime_valid (i := i) (by omega)
  rw [entryOK, if_pos hi] at h
  exact primeScreen_sound (of_decide_eq_true h).1

theorem primeAt_adjacent {i : ℕ} (hi : i+1 < primes.size) : primeAt i < primeAt (i+1) := by
  rw [table_size] at hi
  have h := prime_valid (i := i) (by omega)
  rw [entryOK, if_pos (by omega : i < 901)] at h
  exact (of_decide_eq_true h).2 hi

theorem primeAt_strict {i j : ℕ} (hij : i < j) (hj : j < primes.size) :
    primeAt i < primeAt j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i
      exact primeAt_adjacent hj
    exact (ih (by omega) (by omega)).trans (primeAt_adjacent hj)

theorem primeAt_cap {i : ℕ} (hi : i < primes.size) : primeAt i ≤ 7001 := by
  have last : primeAt 900 = 7001 := by decide +kernel
  rw [←last]
  by_cases he : i=900
  · simp [he]
  rw [table_size] at hi
  exact (primeAt_strict (by omega) (by rw [table_size]; omega)).le

theorem prime_index {q : ℕ} (hq : q.Prime) (hcap : q ≤ 7001) :
    locate q < primes.size ∧ primeAt (locate q) = q := by
  obtain ⟨j,hj,he⟩ := factorial_contains hq hcap
    (fun k hk => primeAt_prime (i := k) (by rw [table_size]; exact hk))
  have hit := seek_hit he 901 0 (Nat.zero_le _) (by simpa using hj)
  simpa only [locate,table_size,Nat.zero_add] using hit

/-- If p has not previously occurred, positive table entry i is a prime no greater than p.
The case of p above the complete table range uses the certified final entry. -/
theorem primeAt_barrier {p i : ℕ} (hp : p.Prime)
    (before : ∀ k, k < i → primeAt k ≠ p) (hlo : 2 ≤ primeAt i) :
    (primeAt i).Prime ∧ primeAt i ≤ p := by
  have hi : i < primes.size := by
    by_contra! h
    have hz : primeAt i=0 := by
      simp [primeAt, show ¬ i < primes.size by omega]
    omega
  refine ⟨primeAt_prime hi, ?_⟩
  by_cases hc : p ≤ 7001
  · obtain ⟨hj, he⟩ := prime_index hp hc
    have hij : i ≤ locate p := by
      by_contra! bad
      exact before _ bad he
    by_cases hEq : i=locate p
    · exact le_of_eq (by simpa [hEq] using he)
    rw [←he]
    exact (primeAt_strict (by omega) hj).le
  · exact (primeAt_cap hi).trans (by omega)

/-- For a real cofactor with minimum prime factor p within the cube or m-th-power cap,
a successful numerical factor selection must return precisely p. Fuel or table exhaustion
retains the conservative return value none. -/
theorem smallFactor_finds {r m p : ℕ} (hp : p.Prime) (hpR : p ∣ r)
    (least : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q) (hpow : p^(max 3 m) ≤ r)
    (fuel i : ℕ) (before : ∀ k, k < i → primeAt k ≠ p) {q : ℕ}
    (hfind : smallFactor r m fuel i = some q) : q=p := by
  exact smallFactor_correct (fun j hprev hlo => primeAt_barrier hp hprev hlo)
    hpR (fun u hu hup hd => (not_lt_of_ge (least u hu hd)) hup) hpow fuel i before q hfind

theorem primeScan_exhaustion (cont : ℕ → ℕ → ℕ → Bool) (a s left fuel i : ℕ)
    (hfloor : ∀ j, i ≤ j → j+left+1 ≤ primes.size → viable a s j (left+1)=true) :
    primeScan cont a s left fuel i = false := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    by_cases done : primes.size < i+left+1
    · simp [primeScan,done]
    have yes := hfloor i (le_refl _) (by omega)
    have hn := ih (i+1) (fun j hj hc => hfloor j (by omega) hc)
    simp [primeScan,done,yes,hn]

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted ArithmeticFunction

private theorem scan_barrier (p : ℕ) (hp : p.Prime) : PrimeBarrier p :=
  fun _ before hlo => primeAt_barrier hp before hlo

set_option maxRecDepth 8192 in
/-- A successful scan reaches the true least remaining prime and its exact exponent.
    All table entries before the returned index are smaller than every remaining prime. -/
theorem primeScan_rest {n a p : ℕ} {ps : List ℕ} (h : Rest n a (p::ps))
    (P : Problem n) (hn : ps ≠ []) (cont : ℕ → ℕ → ℕ → Bool) (fuel i : ℕ)
    (before : ∀ k < i, ∀ q ∈ p::ps, primeAt k < q)
    (accept : primeScan cont a (sigma 1 a) ps.length fuel i = true) :
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true := by
  induction fuel generalizing i with
  | zero => simp [primeScan] at accept
  | succ f ih =>
    by_cases overflow : primes.size < i+ps.length+1
    · simp [primeScan,overflow] at accept
    have hw : window i (p::ps).length := by
      intro k hk
      simp only [List.length_cons] at hk
      exact (primeAt_prime (i := i+k) (by omega)).two_le
    have hv : viable a (sigma 1 a) i (ps.length+1) = true := by
      simpa only [List.length_cons] using
        (viable_of_rest (n := n) (a := a) (i := i) (ps := p::ps)
          scan_barrier h P before hw)
    have both :
        powerScan (fun aa ss => cont aa ss (i+1)) (primeAt i) (primeAt (i+1))
          a (sigma 1 a) (i+1) ps.length 74 (primeAt i) (primeAt i+1) = true ∧
        primeScan cont a (sigma 1 a) ps.length f (i+1) = true := by
      simpa [primeScan,overflow,hv] using accept
    have hp := h.prime p (by simp)
    have hlo : 2 ≤ primeAt i := (primeAt_prime (i := i) (by omega)).two_le
    have hle := (scan_barrier p hp i
      (fun k hk => ne_of_lt (before k hk p (by simp))) hlo).2
    have sorted := (List.pairwise_cons.mp h.sorted).1
    by_cases hit : primeAt i = p
    · have tailBefore : ∀ k < i+1, ∀ q ∈ ps, primeAt k < q := by
        intro k hk q hq
        by_cases he : k=i
        · subst k
          rw [hit]
          exact sorted q hq
        · exact before k (by omega) q (List.mem_cons_of_mem _ hq)
      have remaining : 0 < ps.length := by
        cases ps with
        | nil => exact False.elim (hn rfl)
        | cons q qs => exact Nat.zero_lt_succ _
      have tailWindow : window (i+1) ps.length := by
        intro k hk
        exact (primeAt_prime (i := i+1+k) (by omega)).two_le
      have least : ∀ q ∈ ps, primeAt (i+1) ≤ q := by
        intro q hq
        exact (scan_barrier q (h.prime q (List.mem_cons_of_mem _ hq)) (i+1)
          (fun k hk => ne_of_lt (tailBefore k hk q hq))
          (primeAt_prime (i := i+1) (by omega)).two_le).2
      have final : viable (a*p^(n.factorization p))
          (sigma 1 a*powSum p (n.factorization p)) (i+1) ps.length = true := by
        rw [← h.sigma_mul_head]
        exact viable_of_rest (n := n) (a := a*p^(n.factorization p)) (i := i+1)
          (ps := ps) scan_barrier h.push P tailBefore tailWindow
      have powers : powerScan (fun aa ss => cont aa ss (i+1)) p (primeAt (i+1))
          a (sigma 1 a) (i+1) ps.length 74 (p^1) (powSum p 1) = true := by
        simpa only [hit,pow_one,powSum,Nat.one_mul] using both.1
      have checked := powerScan_visit (fun aa ss => cont aa ss (i+1)) p (primeAt (i+1))
        a (sigma 1 a) (i+1) ps.length (n.factorization p)
        (fun j => p^j) (powSum p) (fun j => pow_succ p j) (fun _ => rfl)
        final 74 1 (h.exp p (by simp))
        (fun k _ hk => power_extension_bounds h P hn hk least) powers
      refine ⟨i+1,tailBefore,?_⟩
      rw [h.sigma_mul_head]
      exact checked
    · apply ih (i+1) _ both.2
      intro k hk q hq
      by_cases he : k=i
      · subst k
        have less : primeAt i < p := lt_of_le_of_ne hle hit
        rcases List.mem_cons.mp hq with eqp | htail
        · simpa only [eqp] using less
        · exact less.trans (sorted q htail)
      · exact before k (by omega) q hq

theorem branch_hit {n a i p : ℕ} {ps : List ℕ} (cont : ℕ → ℕ → ℕ → Bool)
    (P : Problem n) (h : Rest n a (p::ps)) (hn : ps ≠ [])
    (before : ∀ k < i, ∀ q ∈ p::ps, primeAt k < q)
    (accept : primeScan cont a (sigma 1 a) ps.length primes.size i = true) :
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true :=
  primeScan_rest h P hn cont primes.size i before accept

end W9061584.Search
end

section
namespace W9061584.Search

abbrev Continuation := ℕ → ℕ → ℕ → List ℕ → Bool
abbrev Marked := ℕ → Continuation

/-- One ordinary verifier layer, with its recursive calls exposed. -/
def layer (m a s i : ℕ) (ds : List ℕ) (cont : Continuation) : Bool :=
    if limit≤a ∨ 2*a ≤ s then true else
    let g := Nat.gcd s (2*a)
    let ds := ds.filter fun δ => δ%g==0 && !covered a δ
    if ds.isEmpty then true else
    let top := (limit-1)/a
    let modl := s/g
    if m>0 && top/modl≤16 then crtCheck a s g (m+1) (primeAt i) top modl ds
    else if m=0 then false
    else primeScan (fun aa ss j => cont aa ss j ds) a s m primes.size i

/-- Each marked descendant is proved separately. The initial call itself is always checked. -/
def sharded (marked : Marked) : ℕ → Continuation
  | 0, _, _, _, _ => false
  | m+1, a, s, i, ds =>
    layer m a s i ds fun aa ss j dd =>
      marked m aa ss j dd || sharded marked m aa ss j dd

theorem sharded_eq (marked : Marked)
    (hknown : ∀ m a s i ds, marked m a s i ds = true →
      sharded marked m a s i ds = true)
    (m : ℕ) : ∀ a s i ds, sharded marked m a s i ds = verify m a s i ds := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    have hf : (fun a s i ds => marked m a s i ds || sharded marked m a s i ds) = verify m := by
      funext a s i ds
      cases hm : marked m a s i ds with
      | false => simpa [hm] using ih a s i ds
      | true => simp [← ih a s i ds, hknown m a s i ds hm]
    intro a s i ds
    change layer m a s i ds _ = layer m a s i ds (verify m)
    rw [hf]

end W9061584.Search
end

section
namespace W9061584.Search.Cuts
open W9061584.Search
structure Job where
  remaining : ℕ
  a : ℕ
  s : ℕ
  i : ℕ
  ds : List ℕ
deriving DecidableEq

/-- Every jump is authenticated against the complete state after constant-time lookup. -/
def count : ℕ := 194
def jump (a : ℕ) : ℕ :=
  if 158187141 < a then 0 else
  (0x8b0000000000097a000000000000000000000000000000000000000000009a00000000004100000000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300007400005900000000000000000000000000000000000010000000000000009e00000000000000000000000000003d000000a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f00000000000000000000000000000000000000000000000000000027000000000000005c005400000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000a7000000000000910000000000000000001b00000000000000000000000000000000000000000000000000005a0000000000000000002000000000000000000000000000000000000000000000000000000000000000a9000000000016ac000000000000000000000000000000000000b400000000000000007200000000000000000000000000000000000000000000000000003e6c0078000000000000000000510000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000005600250000000000000000000000000000000000b300000000000000000000000000000000000000000000000000000000000000007900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000001a00000000000000000000000000000000000000000000000000000000000000000000000000000000000068000000000000000000000000000073000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c100000000000000009d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f000000000000677d00000000009900000000000000000000009b000000000000000000000000000000000000000000003f0000000000000700000000000000b70000000000000000000024000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000004500000000000000006f000000000000000e0000000000000000000000000000000000000000420000000000000000000000000000000000000000000000000000000000000000000000000000000000000023000000000000000000a00000000000001f00000000000000000000000000ab0000000000000000000000000000000000580000000000000000000000000000000000000000000000002a00000000a600000000000000000000000000000000000000000000000000008d000000002e000000000000000000000000000000000000000000000000000000000000000000000000000000000000004300000000006200000000000000000000a8000000000000000000000000000000000000007e9600000000000000000000000000000000000000000000000000000081360000000000000006000000000000000000000044000000000000003900000000b100001e000000001200000000000000000000bc000000000000006600000000000047b6000000000000000097000000000000000000c00000000d00000000ba000000002c000000000000000000000000000000bf00000000000000b0000000000000000000000000000000006400000000000000004bbe006d00000000000000000000000000000000000057000000000000000000000000000000001800000000000000000c0000000000000000000000000000000000000000000000006100000000000000a10000000000000000000000000000000000000000000000001100002186000000000000000000000000000000000500000000000095000000004e0000000035000000000000000000000000000000000000000000000000b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae00a200000000000000600000af00000000005f00000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000007c002b0000000000000000710000000000004c00000b000000000000000000000000000000000000000000000090000000000000000000520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00000000000000000000000000940000000000a5000000000000000000ad0000007b0000000000000000006500003300000077b2000000293a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c20000000000000000000000000000000000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c00000000000000000000750000000000000000000000000004000000000000000000000000000000000000000000320000530000000a5d0000000000aa00000000000000004800000000000000000000280000000000000000000000000000000000170040000000000000000000008500000000b500000000000000002f00000000001d00000000000000004d000000000000000000000000003100000000000000009f000000004fbba4000070000000000000001900000000000000000000000000000069000000000000000000000000000000000000000000000000490000000000000000000000000000000000030000000000000000000000000000000000004a00000000000000000000000000000000000000000000002d000000000000000000000200000000000000000000000092000000000050008eb8000000000000000000000000000000000000006b000000000000000000001c00000000000000000000000000000089000000000000000000000000000000000000000000000000000000000000008300000000000001000000000000000000000000000000000000000000000000000000005e000000000000006e000000000000000000003c00000000000098000000007600000000003700000000000000000000000000006a00000000000000880000000000000063000000000000000000000000000000009c008700000000009346000000000000000000000000000000000000000000005500220000000000000000000000000000008a00003400000000bd000000003b000000000000002600000000 >>> (8 * (a % 2729))) % 256
def row (j : ℕ) : Job :=
  let z := 0x4004050b124f8000096dbe8500000000000400004121107600008b56a89000000000004004040e101d000008462f07000000000004004050e0eddd400079d095b000000000004004050b0ea60000077a594f000000000004004040f0e100000072c3651000000000004004050a0dbba00006fed7ad000000000004004040e0ce40000068ff055000000000004004050c0cd6da00068d13f5000000000004000040e0c15c00006238e3f000000000004000050c0c096c600620e11f000000000004000050e0b265f0005a60f33000000000004000050b0a22e2000522776d000000000004000040b08ca0000046cfb63000000000004004050a07f968000423e2e9000000000004004050b08016000041ed865000000000004000040b07b0c00003ee502d000000000000004050c0793560003db2013000000000004004050a07814a0003daca6f000000000000004050b06612000033b0d09000000000004000040b06270000031e1c47000000000000404450e0527240002a8edcd000000000004004050e04ea20000289adc9000000000004004051304bf3c00026c6f9d0000000000040040509046e15000250257f000000000004004050c043e9000022f06a700000000000400405110430440002225aa5000000000000404450b03bf600001eae6f9000000000004000050e03af980001e20511000000000000404450a03836a0001cb3b2b000000000004000050b0359d00001b627cf000000000004004050f0359d00001b33b31000000000004000050c032eec00019ec2df000000000004004050e03125400018e30b5000000000000404450902cf8800016c37c1000000000004000050b02ae4000015b80ad0000000000040040608015ca20000bd2c670000000000040044607015ce5d000bb49c7000000000004000050b0154500000b2e453000000000004004060800fa320000877197000004000004404460a00f03c000080b63b000000000004004050b00e2e0000075347d000000000004004050a00d4b200006da4b7000004000004404460900c03000006614f1000000000004004060a00afc800005e413f000000000004004060800a82a00005aab3f000004000004404460900a35ca00056f56540400400040440447060097144000525e0d440000000444004470600899db0004e6a2f000004000004404460a00927c00004ddcdb000000000000404460a008809500048829b004004000404404470800856c4000487e2d000004000004004060900870fc00047d5d90040040004044044706008726700047a51f4040040004044044707007aeb800043826d000004000004404460900753000003dc0d1000000000004000050b00708000003ba1714040040004044044708006af040003b579d0000000000004044609006cd44000398211004004000404404470800676e3400386223000000000004004050e006720000036310b000000000004004060c0066b6d00036196b000000000004004060a006010800033efb50040040004044044708005d048000330375000000000004004050b005dc000003142950000000000000040516005dc000002f9dc30000000000004044608005ab0e0002f81b5000004000004404460a00550f00002e14ff000000000004004060b00567f00002d539100000000000000405150056b800002bfff5000004000004404460a00500dc0002ae769000000000004004060a00511710002a66f34040040004044044705004ea340002a392d0040040004044044707004af3800028d6cd0000000000000040513004fb000002862274040040004044044708004814800027f1ef40400400040440447060049458000277a55000000000004004050b004b00000027117f00000000000000405120048a8000024c459000000000004004050a0046500000248c3d000000000000004050c00474000002462e5000000000004004050b0041a0000022b351000004000004404460900400b00002206fb00000000000400406090040df400021a119000000000000004060c003cd740001fb0f900000000000400406090038b440001f2a650000000000040040608003809a0001e3915000004000004404460900360100001cfc7740400400040440447080032d588001c1c07000000000004004060800360f60001bc7dd000000000000004060a00330900001aadd7000000000000004060b00333c00001a8d5b000000000000404460b002ff8000019d6430000000000040040509003138000019bed9000000000000404460a002cf88000182b890000040000040040609002ca6000017f1f30040040004044044706002cad800017e1b540400400040440447070028f5f8001680cf00000000000040446090023fa0000132b5b0040040004044044708002231200012cb61000000000004004060c0021f480001208794400000004440044706001f0dde00117f5d0000000000040040607001f7ac0001106b50000000000004044608001dfb00000fd5e7000000000004004060b001c9800000f1bdb0000000000040044609001b4680000ee7c1444044440444404480500186a98000ece3b000000000004004060a001ace80000e22514040040004044044708001806a0000d50a5404004000404404470600186a98000d28c7444044440444404480400140500000b723d000000000004004060900157200000b35b30040040004044044705001483e0000ae189004004000004004070600134247000a3c29000000000004004070600116e800009f4dd00400400040440447090011b9800009c02100000000000400406080011df000009429f00000000000000406070011fd0000092aff4400000004440044706000edaf800086cbb0040040004044044708000ec54000080e054040040004044044705000e6a600007b56d0000040000004000707000da420000780450000000000040040706000c8280000720ed4440444404444044804000acfe800064e9f404004000404404470900099c0000055f6b0000000000040040706000868800004c5a5000004000004404460a0008dcc00004c46104404044000400447070007ef7a0004a4bd4040040004044044708000802000004703744404444044440448050006a810000409b34040040004044044705000726000003d6a744404444044440448040006abd00003d0bf0000040000044044609000717000003c7e3004004000004004070600065dd80003696300400400040440447090005dc000003400b40400400040440447080005a0a800031f8f444044440444404480400052be90002f7b100400400040440447080004e2000002af5740400400040440447050004ce00000291cf4040040004044044707000488d800028017444044440444404480400039aa000021a35000000000004004060b0003c00000020e654040040004044044709000333c00001ca7944404444044440448040002da500001a29b00000000000400407060002cd4800019737000004000004404460a0002ee00000196cb00400400040440447050002ee0000018def044040440004004470700029f9000018c3f40400400040440447080002ab2000017abd40400400040440447060002b3f80001764f004004000004004070900028698000164974440444404444044805000237d9000158914440444404444044804000238c000014595000004000004404460900025800000142a1000000000000004060c00023a0000012c7b000000000004004060800020d0000011e8f40400400040440447080001dc4000010a8544404444044440448040001b5a80000fd3b000000000000004060b0001e0000000fbc14040040004044044705000199e00000db45404004000404404470700017fc00000d55d0000000000040040706000157200000c4114440444404444044804000133880000b3674400000004440044706000122f00000a5e7000000000000004060800012c0000009a4d44404444044440448050000e4c000008c6144404444044440448040000f35d00008b8900000400000040007080000e38000007e3f40400400040440447060000e4c000007cc500400400000400407090000d5c0000076dd44404444044440448060000b36000006f0f44404444044440448040000bd1000006c874440444404444044805000099c000005df944404444044440448040000668000003bcd404004000404404470900005ac0000032f1404004000404404470800004ba000002a15444044440444404480600003bc600002505444044440444404480400003e800000242d44404444044440448050000333c00001f53444044440444404480400002228000013ef404004000404404470900001e00000010fb444044440444404480400001af100000f81000000000004004070600001a4000000f1540400400040440447080000190000000e074440444404444044805000014c800000cc344404444044440448050000111000000a71404004000404404470500000f000000081f444044440444404480400000b60000006a54440444404444044804000008e80000052b44404444044440448060000069e0000041d4440444404444044804000003c8000002374440444404444044806000002300000015f4440444404444044805000001e000000129444044440444404480400000140000000bd >>> (140*j)
  ⟨(z >>> 72)%16, z%4294967296, (z >>> 32)%4294967296,
    (z >>> 64)%256, goals.filter fun d => (z >>> 76).testBit d⟩

def marked (m a s i : ℕ) (ds : List ℕ) : Bool :=
  let j := jump a
  if 0<j ∧ j≤count then decide (row (j-1) = ⟨m,a,s,i,ds⟩) else false

def stage (j : ℕ) : Bool :=
  let r := row j
  sharded marked r.remaining r.a r.s r.i r.ds

theorem marked_ok_of_certificates (allStages : ∀ j, j<count → stage j=true)
    (m a s i : ℕ) (ds : List ℕ) (h : marked m a s i ds=true) :
    sharded marked m a s i ds=true := by
  by_cases hj : 0<jump a ∧ jump a≤count
  · have he : row (jump a-1) = ⟨m,a,s,i,ds⟩ := by
      simpa [marked,hj] using h
    have hst := allStages (jump a-1) (by omega)
    unfold stage at hst
    rw [he] at hst
    exact hst
  · simp [marked,hj] at h

end W9061584.Search.Cuts
end

section
namespace W9061584.Search.Cuts




set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage0 : stage 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage1 : stage 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage2 : stage 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage3 : stage 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage4 : stage 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage5 : stage 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage6 : stage 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage7 : stage 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage8 : stage 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage9 : stage 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage10 : stage 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage11 : stage 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage12 : stage 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage13 : stage 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage14 : stage 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage15 : stage 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage16 : stage 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage17 : stage 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage18 : stage 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage19 : stage 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage20 : stage 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage21 : stage 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage22 : stage 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage23 : stage 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage24 : stage 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage25 : stage 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage26 : stage 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage27 : stage 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage28 : stage 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage29 : stage 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage30 : stage 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage31 : stage 31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage32 : stage 32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage33 : stage 33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage34 : stage 34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage35 : stage 35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage36 : stage 36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage37 : stage 37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage38 : stage 38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage39 : stage 39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage40 : stage 40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage41 : stage 41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage42 : stage 42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage43 : stage 43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage44 : stage 44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage45 : stage 45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage46 : stage 46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage47 : stage 47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage48 : stage 48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage49 : stage 49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage50 : stage 50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage51 : stage 51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage52 : stage 52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage53 : stage 53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage54 : stage 54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage55 : stage 55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage56 : stage 56 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage57 : stage 57 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage58 : stage 58 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage59 : stage 59 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage60 : stage 60 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage61 : stage 61 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage62 : stage 62 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage63 : stage 63 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage64 : stage 64 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage65 : stage 65 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage66 : stage 66 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage67 : stage 67 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage68 : stage 68 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage69 : stage 69 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage70 : stage 70 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage71 : stage 71 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage72 : stage 72 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage73 : stage 73 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage74 : stage 74 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage75 : stage 75 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage76 : stage 76 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage77 : stage 77 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage78 : stage 78 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage79 : stage 79 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage80 : stage 80 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage81 : stage 81 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage82 : stage 82 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage83 : stage 83 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage84 : stage 84 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage85 : stage 85 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage86 : stage 86 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage87 : stage 87 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage88 : stage 88 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage89 : stage 89 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage90 : stage 90 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage91 : stage 91 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage92 : stage 92 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage93 : stage 93 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage94 : stage 94 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage95 : stage 95 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage96 : stage 96 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage97 : stage 97 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage98 : stage 98 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage99 : stage 99 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage100 : stage 100 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage101 : stage 101 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage102 : stage 102 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage103 : stage 103 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage104 : stage 104 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage105 : stage 105 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage106 : stage 106 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage107 : stage 107 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage108 : stage 108 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage109 : stage 109 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage110 : stage 110 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage111 : stage 111 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage112 : stage 112 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage113 : stage 113 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage114 : stage 114 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage115 : stage 115 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage116 : stage 116 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage117 : stage 117 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage118 : stage 118 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage119 : stage 119 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage120 : stage 120 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage121 : stage 121 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage122 : stage 122 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage123 : stage 123 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage124 : stage 124 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage125 : stage 125 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage126 : stage 126 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage127 : stage 127 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage128 : stage 128 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage129 : stage 129 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage130 : stage 130 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage131 : stage 131 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage132 : stage 132 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage133 : stage 133 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage134 : stage 134 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage135 : stage 135 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage136 : stage 136 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage137 : stage 137 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage138 : stage 138 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage139 : stage 139 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage140 : stage 140 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage141 : stage 141 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage142 : stage 142 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage143 : stage 143 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage144 : stage 144 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage145 : stage 145 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage146 : stage 146 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage147 : stage 147 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage148 : stage 148 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage149 : stage 149 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage150 : stage 150 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage151 : stage 151 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage152 : stage 152 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage153 : stage 153 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage154 : stage 154 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage155 : stage 155 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage156 : stage 156 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage157 : stage 157 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage158 : stage 158 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage159 : stage 159 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage160 : stage 160 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage161 : stage 161 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage162 : stage 162 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage163 : stage 163 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage164 : stage 164 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage165 : stage 165 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage166 : stage 166 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage167 : stage 167 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage168 : stage 168 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage169 : stage 169 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage170 : stage 170 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage171 : stage 171 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage172 : stage 172 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage173 : stage 173 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage174 : stage 174 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage175 : stage 175 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage176 : stage 176 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage177 : stage 177 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage178 : stage 178 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage179 : stage 179 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage180 : stage 180 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage181 : stage 181 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage182 : stage 182 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage183 : stage 183 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage184 : stage 184 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage185 : stage 185 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage186 : stage 186 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage187 : stage 187 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage188 : stage 188 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage189 : stage 189 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage190 : stage 190 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage191 : stage 191 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage192 : stage 192 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage193 : stage 193 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem allStageSpan : checkedSpan stage 0 194 :=
  joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (singletonSpan stage0) (joinSpans (singletonSpan stage1) (singletonSpan stage2))) (joinSpans (singletonSpan stage3) (joinSpans (singletonSpan stage4) (singletonSpan stage5)))) (joinSpans (joinSpans (singletonSpan stage6) (joinSpans (singletonSpan stage7) (singletonSpan stage8))) (joinSpans (singletonSpan stage9) (joinSpans (singletonSpan stage10) (singletonSpan stage11))))) (joinSpans (joinSpans (joinSpans (singletonSpan stage12) (joinSpans (singletonSpan stage13) (singletonSpan stage14))) (joinSpans (singletonSpan stage15) (joinSpans (singletonSpan stage16) (singletonSpan stage17)))) (joinSpans (joinSpans (singletonSpan stage18) (joinSpans (singletonSpan stage19) (singletonSpan stage20))) (joinSpans (singletonSpan stage21) (joinSpans (singletonSpan stage22) (singletonSpan stage23)))))) (joinSpans (joinSpans (joinSpans (joinSpans (singletonSpan stage24) (joinSpans (singletonSpan stage25) (singletonSpan stage26))) (joinSpans (singletonSpan stage27) (joinSpans (singletonSpan stage28) (singletonSpan stage29)))) (joinSpans (joinSpans (singletonSpan stage30) (joinSpans (singletonSpan stage31) (singletonSpan stage32))) (joinSpans (singletonSpan stage33) (joinSpans (singletonSpan stage34) (singletonSpan stage35))))) (joinSpans (joinSpans (joinSpans (singletonSpan stage36) (joinSpans (singletonSpan stage37) (singletonSpan stage38))) (joinSpans (singletonSpan stage39) (joinSpans (singletonSpan stage40) (singletonSpan stage41)))) (joinSpans (joinSpans (singletonSpan stage42) (joinSpans (singletonSpan stage43) (singletonSpan stage44))) (joinSpans (singletonSpan stage45) (joinSpans (singletonSpan stage46) (singletonSpan stage47))))))) (joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (singletonSpan stage48) (joinSpans (singletonSpan stage49) (singletonSpan stage50))) (joinSpans (singletonSpan stage51) (joinSpans (singletonSpan stage52) (singletonSpan stage53)))) (joinSpans (joinSpans (singletonSpan stage54) (joinSpans (singletonSpan stage55) (singletonSpan stage56))) (joinSpans (singletonSpan stage57) (joinSpans (singletonSpan stage58) (singletonSpan stage59))))) (joinSpans (joinSpans (joinSpans (singletonSpan stage60) (joinSpans (singletonSpan stage61) (singletonSpan stage62))) (joinSpans (singletonSpan stage63) (joinSpans (singletonSpan stage64) (singletonSpan stage65)))) (joinSpans (joinSpans (singletonSpan stage66) (joinSpans (singletonSpan stage67) (singletonSpan stage68))) (joinSpans (singletonSpan stage69) (joinSpans (singletonSpan stage70) (singletonSpan stage71)))))) (joinSpans (joinSpans (joinSpans (joinSpans (singletonSpan stage72) (joinSpans (singletonSpan stage73) (singletonSpan stage74))) (joinSpans (singletonSpan stage75) (joinSpans (singletonSpan stage76) (singletonSpan stage77)))) (joinSpans (joinSpans (singletonSpan stage78) (joinSpans (singletonSpan stage79) (singletonSpan stage80))) (joinSpans (singletonSpan stage81) (joinSpans (singletonSpan stage82) (singletonSpan stage83))))) (joinSpans (joinSpans (joinSpans (singletonSpan stage84) (joinSpans (singletonSpan stage85) (singletonSpan stage86))) (joinSpans (singletonSpan stage87) (joinSpans (singletonSpan stage88) (singletonSpan stage89)))) (joinSpans (joinSpans (singletonSpan stage90) (joinSpans (singletonSpan stage91) (singletonSpan stage92))) (joinSpans (joinSpans (singletonSpan stage93) (singletonSpan stage94)) (joinSpans (singletonSpan stage95) (singletonSpan stage96)))))))) (joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (singletonSpan stage97) (joinSpans (singletonSpan stage98) (singletonSpan stage99))) (joinSpans (singletonSpan stage100) (joinSpans (singletonSpan stage101) (singletonSpan stage102)))) (joinSpans (joinSpans (singletonSpan stage103) (joinSpans (singletonSpan stage104) (singletonSpan stage105))) (joinSpans (singletonSpan stage106) (joinSpans (singletonSpan stage107) (singletonSpan stage108))))) (joinSpans (joinSpans (joinSpans (singletonSpan stage109) (joinSpans (singletonSpan stage110) (singletonSpan stage111))) (joinSpans (singletonSpan stage112) (joinSpans (singletonSpan stage113) (singletonSpan stage114)))) (joinSpans (joinSpans (singletonSpan stage115) (joinSpans (singletonSpan stage116) (singletonSpan stage117))) (joinSpans (singletonSpan stage118) (joinSpans (singletonSpan stage119) (singletonSpan stage120)))))) (joinSpans (joinSpans (joinSpans (joinSpans (singletonSpan stage121) (joinSpans (singletonSpan stage122) (singletonSpan stage123))) (joinSpans (singletonSpan stage124) (joinSpans (singletonSpan stage125) (singletonSpan stage126)))) (joinSpans (joinSpans (singletonSpan stage127) (joinSpans (singletonSpan stage128) (singletonSpan stage129))) (joinSpans (singletonSpan stage130) (joinSpans (singletonSpan stage131) (singletonSpan stage132))))) (joinSpans (joinSpans (joinSpans (singletonSpan stage133) (joinSpans (singletonSpan stage134) (singletonSpan stage135))) (joinSpans (singletonSpan stage136) (joinSpans (singletonSpan stage137) (singletonSpan stage138)))) (joinSpans (joinSpans (singletonSpan stage139) (joinSpans (singletonSpan stage140) (singletonSpan stage141))) (joinSpans (singletonSpan stage142) (joinSpans (singletonSpan stage143) (singletonSpan stage144))))))) (joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (singletonSpan stage145) (joinSpans (singletonSpan stage146) (singletonSpan stage147))) (joinSpans (singletonSpan stage148) (joinSpans (singletonSpan stage149) (singletonSpan stage150)))) (joinSpans (joinSpans (singletonSpan stage151) (joinSpans (singletonSpan stage152) (singletonSpan stage153))) (joinSpans (singletonSpan stage154) (joinSpans (singletonSpan stage155) (singletonSpan stage156))))) (joinSpans (joinSpans (joinSpans (singletonSpan stage157) (joinSpans (singletonSpan stage158) (singletonSpan stage159))) (joinSpans (singletonSpan stage160) (joinSpans (singletonSpan stage161) (singletonSpan stage162)))) (joinSpans (joinSpans (singletonSpan stage163) (joinSpans (singletonSpan stage164) (singletonSpan stage165))) (joinSpans (singletonSpan stage166) (joinSpans (singletonSpan stage167) (singletonSpan stage168)))))) (joinSpans (joinSpans (joinSpans (joinSpans (singletonSpan stage169) (joinSpans (singletonSpan stage170) (singletonSpan stage171))) (joinSpans (singletonSpan stage172) (joinSpans (singletonSpan stage173) (singletonSpan stage174)))) (joinSpans (joinSpans (singletonSpan stage175) (joinSpans (singletonSpan stage176) (singletonSpan stage177))) (joinSpans (singletonSpan stage178) (joinSpans (singletonSpan stage179) (singletonSpan stage180))))) (joinSpans (joinSpans (joinSpans (singletonSpan stage181) (joinSpans (singletonSpan stage182) (singletonSpan stage183))) (joinSpans (singletonSpan stage184) (joinSpans (singletonSpan stage185) (singletonSpan stage186)))) (joinSpans (joinSpans (singletonSpan stage187) (joinSpans (singletonSpan stage188) (singletonSpan stage189))) (joinSpans (joinSpans (singletonSpan stage190) (singletonSpan stage191)) (joinSpans (singletonSpan stage192) (singletonSpan stage193))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem allStages (j : ℕ) (hj : j < count) : stage j=true :=
  allStageSpan j (Nat.zero_le _) (by simpa only [count] using hj)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem cut_eq (m a s i : ℕ) (ds : List ℕ) :
    sharded marked m a s i ds = verify m a s i ds :=
  sharded_eq marked (marked_ok_of_certificates allStages) m a s i ds

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
def rootStage (e : ℕ) : Bool :=
  let a := 3^e
  sharded marked 9 a ((3*a-1)/2) 3 goals

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root3 : rootStage 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root4 : rootStage 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root5 : rootStage 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root6 : rootStage 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root7 : rootStage 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root8 : rootStage 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root9 : rootStage 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root10 : rootStage 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root11 : rootStage 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root12 : rootStage 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root13 : rootStage 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root14 : rootStage 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root15 : rootStage 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root16 : rootStage 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root17 : rootStage 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root18 : rootStage 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root19 : rootStage 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root20 : rootStage 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root21 : rootStage 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root22 : rootStage 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root23 : rootStage 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root24 : rootStage 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root25 : rootStage 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root26 : rootStage 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root27 : rootStage 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root28 : rootStage 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root29 : rootStage 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root30 : rootStage 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root31 : rootStage 31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root32 : rootStage 32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root33 : rootStage 33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root34 : rootStage 34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root35 : rootStage 35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root36 : rootStage 36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root37 : rootStage 37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root38 : rootStage 38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root39 : rootStage 39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root40 : rootStage 40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root41 : rootStage 41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root42 : rootStage 42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root43 : rootStage 43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root44 : rootStage 44 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem exhaustion {e : ℕ} (he : 3 ≤ e) (hu : e ≤ 44) : checkExponent e = true := by
  have hroot : rootStage e = true := by
    interval_cases e
    · exact root3
    · exact root4
    · exact root5
    · exact root6
    · exact root7
    · exact root8
    · exact root9
    · exact root10
    · exact root11
    · exact root12
    · exact root13
    · exact root14
    · exact root15
    · exact root16
    · exact root17
    · exact root18
    · exact root19
    · exact root20
    · exact root21
    · exact root22
    · exact root23
    · exact root24
    · exact root25
    · exact root26
    · exact root27
    · exact root28
    · exact root29
    · exact root30
    · exact root31
    · exact root32
    · exact root33
    · exact root34
    · exact root35
    · exact root36
    · exact root37
    · exact root38
    · exact root39
    · exact root40
    · exact root41
    · exact root42
    · exact root43
    · exact root44
  simpa only [rootStage, checkExponent, cut_eq] using hroot

end W9061584.Search.Cuts
end

open W9061584.Search in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1.H1 := by
  intro n bound odd abundant primitive card exp noFive excess
  exact canonical_case (fun _ hp _ before pos => primeAt_barrier hp before pos)
    (@branch_hit) (fun _ lo hi => Cuts.exhaustion lo hi)
    ⟨bound,abundant,primitive⟩ odd card exp noFive excess
