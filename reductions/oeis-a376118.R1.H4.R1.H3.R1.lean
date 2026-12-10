import OMAReductions.R_oeis_a376118_R1_H4_R1

-- Reduction oeis-a376118.R1.H4.R1.H3.R1 of step oeis-a376118.R1.H4.R1.H3
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28b78956f6e20ef22403ffa80ad97cf2940aa6fb/proofs/oeis-a376118.R3.H1.lean

/-! Extract the three length-23 witnesses from the merged lower-bound
certificate. Lean checks the Pratt dependencies, proper divisors of the
other assignments, and the digit counts. -/

namespace A376118TwentyThree

/-- Repeated squaring with a fixed recursion depth. The separate exponent bound is verified. -/
private def powerMod (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % n
  | t+1, a, e =>
    if e = 0 then 1 % n else
    let b := powerMod n t (a*a % n) (e/2)
    if e % 2 = 0 then b else (a*b)%n

private theorem powerMod_spec (n t a e : Nat) (h : e < 2^t) :
    ((powerMod n t a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  induction t generalizing a e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [powerMod, he, ZMod.natCast_mod]
  | succ t ih =>
    by_cases he : e = 0
    · simp [powerMod, he, ZMod.natCast_mod]
    rw [powerMod, if_neg he]
    have hd : e/2 < 2^t := by rw [pow_succ] at h; omega
    have ih' := ih (a*a%n) (e/2) hd
    rw [ZMod.natCast_mod, Nat.cast_mul, ← sq (a : ZMod n), ← pow_mul] at ih'
    split
    next even =>
      rw [ih', show 2*(e/2)=e by omega]
    next odd =>
      rw [ZMod.natCast_mod, Nat.cast_mul, ih', ← pow_succ',
        show 2*(e/2)+1=e by omega]

private def residue (n a e : Nat) := powerMod n 80 a e % n

private theorem residue_spec {n a e : Nat} (he : e < 2^80) :
    residue n a e = ((a : ZMod n)^e).val := by
  rw [← powerMod_spec n 80 a e he, ZMod.val_natCast]
  rfl

private theorem certifyPrime (n a : Nat) (factors : List Nat)
    (bound : n < 2^80) (pos : 1 < n)
    (product : factors.prod = n-1) (primes : ∀ q ∈ factors, Nat.Prime q)
    (one : residue n a (n-1) = 1)
    (proper : factors.all (fun q => residue n a ((n-1)/q) != 1) = true) : Nat.Prime n := by
  have e : n-1 < 2^80 := by omega
  let : NeZero n := ⟨by omega⟩
  apply lucas_primality n (a : ZMod n)
  · apply ZMod.val_injective
    rw [← residue_spec e, one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt pos]
  · intro q hq hdiv eq
    have member : q ∈ factors := mem_list_primes_of_dvd_prod
      (Nat.prime_iff.mp hq) (fun x hx => Nat.prime_iff.mp (primes x hx))
      (product.symm ▸ hdiv)
    have bad := List.all_eq_true.mp proper q member
    have eb : (n-1)/q < 2^80 := lt_of_le_of_lt (Nat.div_le_self ..) e
    rw [residue_spec eb, eq, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt pos] at bad
    simp at bad

private inductive PrimeList : List Nat → Prop
  | nil : PrimeList []
  | cons {p : Nat} {fs : List Nat} : p.Prime → PrimeList fs → PrimeList (p::fs)

private theorem PrimeList.members {fs : List Nat} (h : PrimeList fs) : ∀ p ∈ fs, Nat.Prime p := by
  induction h with
  | nil => simp
  | cons hp _ ih => exact fun p h => (List.mem_cons.mp h).elim (fun he => he ▸ hp) (ih p)

private theorem pratt (p a : Nat) (fs : List Nat) (hp : PrimeList fs)
    (valid : (decide (p < 2^80 ∧ 1 < p) && fs.prod == p-1 && residue p a (p-1) == 1 &&
        fs.all (fun q => residue p a ((p-1)/q) != 1)) = true) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  exact certifyPrime p a fs valid.1.1.1.1 valid.1.1.1.2 valid.1.1.2 hp.members valid.1.2 valid.2

end A376118TwentyThree
namespace A376118TwentyThree
open OMA.S_oeis_a376118

private def assignments : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (assignments k).flatMap fun t => (List.range 10).map fun a => a :: t

private theorem in_assignments (ds : List Nat) (h : ∀ d ∈ ds, d < 10) : ds ∈ assignments ds.length := by
  induction ds with
  | nil => simp [assignments]
  | cons a t ih =>
    exact List.mem_flatMap.mpr ⟨t, ih (fun v hv => h v (by simp [hv])),
      List.mem_map.mpr ⟨a, List.mem_range.mpr (h a (by simp)), rfl⟩⟩

private def value (key ds : List Nat) := Nat.ofDigits 10 (key.map (fun j => ds.getD j 0))

private def choices (key : List Nat) (k : Nat) := ((assignments k).filter
    (fun ds => decide ds.Nodup)).map (value key)

private def digit (p i : Nat) := (Nat.digits 10 p).getD i 0

private theorem getD_is_get (xs : List Nat) (i : Nat) (h : i < xs.length) :
    xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem digit_lt (p i : Nat) (h : i < (Nat.digits 10 p).length) : digit p i < 10 := by
  rw [digit, getD_is_get _ _ h]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem h)

private structure Models (p : Nat) (key reps : List Nat) : Prop where
  len : key.length = (Nat.digits 10 p).length
  reps_ok : ∀ j : Fin reps.length, reps[j.val] < key.length
  keys_ok : ∀ i : Fin key.length, key[i.val] < reps.length
  labels : ∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)
  distinct : (reps.map (digit p)).Nodup

private instance (p : Nat) (key reps : List Nat) : Decidable (Models p key reps) :=
  decidable_of_iff' (key.length = (Nat.digits 10 p).length ∧
    (∀ j : Fin reps.length, reps[j.val] < key.length) ∧
    (∀ i : Fin key.length, key[i.val] < reps.length) ∧
    (∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)) ∧
    (reps.map (digit p)).Nodup) ⟨fun h => ⟨h.len, h.reps_ok, h.keys_ok, h.labels, h.distinct⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

private theorem covers {p q : Nat} {key reps : List Nat} (m : Models p key reps) (same : SamePattern p q) :
    q ∈ choices key reps.length := by
  let ds := reps.map (digit q)
  have lq := m.len.trans same.1
  have digit_eq (i j : Nat) (hi : i < key.length) (hj : j < key.length) :
      digit p i = digit p j ↔ digit q i = digit q j :=
    same.2 i j (m.len ▸ hi) (m.len ▸ hj)
  have distinct : ds.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < reps.length := by simpa [ds] using i.isLt
    have hj : j.val < reps.length := by simpa [ds] using j.isLt
    have eq' : digit q (reps[i.val]) = digit q (reps[j.val]) := by simpa [ds] using eq
    have eqp := (digit_eq _ _ (m.reps_ok ⟨_,hi⟩) (m.reps_ok ⟨_,hj⟩)).mpr eq'
    have c := m.distinct.getElem_inj_iff (i := i.val) (j := j.val)
        (hi := by simpa using hi) (hj := by simpa using hj)
    exact Fin.ext (c.mp (by simpa using eqp))
  have all_digits : ∀ d ∈ ds, d < 10 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    exact digit_lt _ _ (lq ▸ m.reps_ok ⟨i,hi⟩)
  have belongs : ds ∈ assignments reps.length := by simpa [ds] using in_assignments ds all_digits
  apply List.mem_map.mpr
  refine ⟨ds, List.mem_filter.mpr ⟨belongs, by simpa using distinct⟩, ?_⟩
  rw [value, ← Nat.ofDigits_digits 10 q]
  congr 1
  apply List.ext_getElem (by simpa using lq)
  intro i hi hq
  have hx : i < key.length := by simpa using hi
  have hk : key[i] < reps.length := m.keys_ok ⟨i,hx⟩
  have hr : reps[key[i]] < key.length := m.reps_ok ⟨_,hk⟩
  have z := m.labels ⟨i,hx⟩
  rw [getD_is_get reps _ hk] at z
  have w := (digit_eq _ _ hx hr).mp z
  rw [digit, getD_is_get _ _ hq] at w
  simp only [List.getElem_map]
  rw [getD_is_get ds _ (by simpa [ds] using hk)]
  simpa only [ds, List.getElem_map] using w.symm

/-- The threshold discards only numbers shorter than the original digit pattern. -/
private def boundedChoices (key : List Nat) (k : Nat) :=
  (choices key k).filter (fun q => decide (10^key.length ≤ 10*q))

private def exclusions (p : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, d::ds => (x == p || (1 < d && d < x && x%d == 0)) && exclusions p xs ds
  | _, _ => false

private theorem exclusion_sound {p q : Nat} (xs factors : List Nat) (ok : exclusions p xs factors = true)
    (mem : q ∈ xs) (prime : q.Prime) : q = p := by
  induction xs generalizing factors with
  | nil => simp at mem
  | cons x xs ih =>
    cases factors with
    | nil => simp [exclusions] at ok
    | cons d ds =>
      simp only [exclusions, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at ok
      rcases List.mem_cons.mp mem with rfl | ht
      · rcases ok.1 with h | ⟨⟨h1,h2⟩,h3⟩
        · exact h
        · rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
      · exact ih ds ok.2 ht

private theorem term_of_cert {p : Nat} (key reps factors : List Nat) (hp : p.Prime)
    (pal : (Nat.digits 10 p).reverse = Nat.digits 10 p) (m : Models p key reps)
    (check : exclusions p (boundedChoices key reps.length) factors = true) : IsTerm p := by
  refine ⟨hp, pal, fun q hq same => ?_⟩
  apply exclusion_sound _ _ check _ hq
  apply List.mem_filter.mpr
  refine ⟨covers m same, ?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len, same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hq.ne_zero

end A376118TwentyThree
namespace A376118TwentyThree

private structure Node where
  n : Nat
  a : Nat
  children : List Nat
deriving Inhabited


private def unpackDigits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, code => if code = 0 then [] else (code % base - 1) :: unpackDigits base fuel (code/base)

private def readNode (code : Nat) : Node :=
  ⟨code % 2^80, (code / 2^80) % 256, unpackDigits 8192 80 (code / 2^88)⟩

private def primeTest (p a : Nat) (fs : List Nat) :=
  decide (p < 2^80 ∧ 1 < p) && fs.prod == p-1 && residue p a (p-1) == 1 &&
    fs.all (fun q => residue p a ((p-1)/q) != 1)

private def checkNode (db : Nat → Nat) (i : Nat) :=
  let node := readNode (db i)
  node.n == 2 || ((node.children.all fun j => j < i) &&
    primeTest node.n node.a (node.children.map fun j => (readNode (db j)).n))

private theorem listOfMembers {fs : List Nat} (h : ∀ p ∈ fs, Nat.Prime p) : PrimeList fs := by
  induction fs with
  | nil => exact .nil
  | cons n ns ih => exact .cons (h n (by simp)) (ih (fun p hp => h p (by simp [hp])))

private theorem primesChecked (db : Nat → Nat) (N : Nat) (check : (List.range N).all (checkNode db) = true)
    (i : Nat) (hi : i < N) : (readNode (db i)).n.Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have c := List.all_eq_true.mp check i (List.mem_range.mpr hi)
    simp only [checkNode, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c
    rcases c with two | ⟨downs, ok⟩
    · rw [two]; exact Nat.prime_two
    · apply pratt _ _ _ (listOfMembers ?_) ok
      intro p hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      have lt : j < i := by simpa using List.all_eq_true.mp downs j hj
      exact ih j lt (lt_trans lt hi)

end A376118TwentyThree

namespace A376118TwentyThree
open OMA.S_oeis_a376118

private def properDivisor (n d : Nat) := decide (1 < d ∧ d < n ∧ n % d = 0)

private theorem composite_of_divisor {n d : Nat} (passed : properDivisor n d = true) : ¬ n.Prime := by
  intro hp
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (p := 1 < d ∧ d < n ∧ n % d = 0) passed
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h₃) with he | he <;> omega

private def smallDivisors : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

private def filterComposite (p : Nat) : List Nat → List Nat → Bool
  | [] => fun fs => fs.isEmpty
  | n::ns => fun fs =>
    if n == p || smallDivisors.any (properDivisor n) then filterComposite p ns fs
    else match fs with
      | [] => false
      | d::ds => properDivisor n d && filterComposite p ns ds

private theorem filterComposite_sound {p q : Nat} (ns fs : List Nat) (ok : filterComposite p ns fs = true)
    (mem : q ∈ ns) (prime : q.Prime) : q = p := by
  induction ns generalizing fs with
  | nil => simp at mem
  | cons n ns ih =>
    rw [filterComposite] at ok
    split at ok
    next h =>
      rcases List.mem_cons.mp mem with rfl | ht
      · simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
        rcases h with eq | ⟨d,_,hd⟩
        · exact eq
        · exact (composite_of_divisor hd prime).elim
      · exact ih fs ok ht
    next h =>
      cases fs with
      | nil => simp at ok
      | cons d ds =>
        have both : properDivisor n d = true ∧ filterComposite p ns ds = true := by simpa only [Bool.and_eq_true] using ok
        obtain ⟨hd, rest⟩ := both
        rcases List.mem_cons.mp mem with rfl | ht
        · exact (composite_of_divisor hd prime).elim
        · exact ih ds rest ht

private structure OneRow where
  primeIndex : Nat
  key : List Nat
  reps : List Nat
  divisors : List Nat
deriving Inhabited


private def readOne (p code : Nat) : OneRow :=
  let digits := Nat.digits 10 p
  let names := digits.foldl (fun names d => if names.contains d then names else names ++ [d]) ([] : List Nat)
  ⟨code % 8192, digits.map names.idxOf, names.map digits.idxOf,
    unpackDigits (2^((code/8192)%128)) 1000 (code / 2^20)⟩

private def checkOne (db : Nat → Nat) (N : Nat) (ps : Array Nat) (rows : Nat → Nat) (i : Nat) :=
  let n := ps[i]!
  let r := readOne n (rows i)
  decide (r.primeIndex < N) && (readNode (db r.primeIndex)).n == n &&
    decide ((Nat.digits 10 n).reverse = Nat.digits 10 n) &&
    decide (Models n r.key r.reps) && filterComposite n (boundedChoices r.key r.reps.length) r.divisors

private theorem checkedOne {db : Nat → Nat} {N : Nat} (primes : ∀ j < N, (readNode (db j)).n.Prime)
    (ps : Array Nat) (rows : Nat → Nat) (i : Nat) (ok : checkOne db N ps rows i = true) : IsTerm ps[i]! := by
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨idx,eq⟩,pal⟩,m⟩,checks⟩ := ok
  refine ⟨eq ▸ primes _ idx, pal, fun q hq same => ?_⟩
  apply filterComposite_sound _ _ checks _ hq
  apply List.mem_filter.mpr
  refine ⟨covers m same, ?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len, same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hq.ne_zero


private def witnessNodes : Array Nat := #[
  0x2,
  0x10200000000000000000003,
  0x20010200000000000000000005,
  0x6001020000000000000000000b,
  0x100040010200000000000000000043,
  0x14002001020000000000000000010d,
  0x300040020010300000000000000000869,
  0xe00300180040020010300000000000000069209,
  0x8002001020000000000000000000d,
  0x80040020010300000000000000000011,
  0x100080020010200000000000000000025,
  0x40010300000000000000000007,
  0x30002001020000000000000000001d,
  0x680300180010200000000000000000b1b,
  0x6800c00600102000000000000000005ab,
  0x7800c002001020000000000000000715d,
  0x4001c00b00180040020010300000000001c6e5184b9,
  0x88004002001030000000000e3728c25c9,
  0x120050024002001020000000311678bf27a15,
  0x13004000c00400103025cbdd2601c11400e27,
  0x800400200100080040020010300000000000000000101,
  0x600300080040020010300000000000000000191,
  0x30004001030000000000000000002b,
  0x5c00600107000000000000000001af,
  0x3000400200080040020010b000000000000000003f1,
  0x3001000800200102000000000000000000b5,
  0x34002001000400200105000000000000000032e9,
  0x180040020010600000000000000000029,
  0x380010200000000000000000053,
  0x200040020010300000000000000000059,
  0x3c00102000000000000000000b3,
  0x3e0010700000000000000000167,
  0x400010b000000000000000002cf,
  0x10807401400102000000000000001ef5db,
  0x11006c03201800b005400600106028279c8b55807f0bc63,
  0x1000800400200080040020010a00000000000000000511,
  0x80010500000000000000000017,
  0x4a001050000000000000000002f,
  0x13000c00200102000000000000000003ad,
  0x4e00d00200100020010200000000000000c98945,
  0x400100080040020010500000000000000000061,
  0xa40020010200000000000000000185,
  0x12002001000400200105000000000000000003a9,
  0x5600400200100040010b00000000000000722e03,
  0x5802a00100080040010300000000002498fb7a2b,
  0x2d0140090012001050ed33cbe5e1e458a12b7
]

private def witnessValues : Array Nat := #[11155511521212511555111, 11851585158585158515811, 70009770799099707790007]

private def witnessRows : Array Nat := #[
  0x28e0000000010e00000c5f78c0000000013800000000068000000006bc00000000440000000000e4000000211c8000000024060000052eea80000000049e0000000048c000000000b4000000000b4000213505560000000023c0000000015e0000000031e0000023655200df62624f200003c56fe800000000192000000000c6000000001a6000000000c000000000096000000009f00000000037200003f915b6000000005cc00000270176000000001b0000000001160000001c9ca0000000031400000000242000000001b0000000043500000000033e0000000033800000000260000000000d40000000384c00000000dd4cc7f5fe82020000000705800000d2891600000000cec000000000e6000000002e400004ea366e0000000010200223fa173a000000002780000033b44e000000001a600000000d2200065e302500000000028e0000000013a000000022500000000919a000667333a000000cb39be00000000234000000503ac000000000f000000000c9e00037341e16000000001a40000000006600000000066000000000660000000006600000000066000000000660000000006600000000066000000000660000000006658013,
  0x27acc7fc000019c2d80000943b60000068750000008df600000003980048a77740000016f280000ae3d25131248338000000072d7fae7a0280000000e000000aacb80000000b600000001b8047456d7200000004f80000b34c200000002580000a904014e4c906000000033360000004d100000001f80000000588000002d000000000d6800b180166000000023000000029400000024200000001e80005c73cb00000000c60000000198000000066000000019800000009e004caa49e000000062c0003c9c0d8007b951604c022,
  0x3785546086acfe60000004c800485de7200000032a028e50cb800000006c001f680180000066b600000015c00000f926000000306000000d3e0000000ae00000023c00ac55b280759f23480000001f8000ec795c000aabec6c3daf9df0000000072000ec5cd4000068f040000000d4000000066037d7d67c000000098000002ea6000000426000002abc0000001bc2d035de00000000a6800000017600000045e00000050c0000001a40000002f600000009e0000026ae00000056600000015e000000066006710e2801ed1b55400000013e000000084000000aac0000026ae58a4a2a92000405d3400005793800004673c00046d6540000471b609195eee20000000c200008621c00000026c0000024b04802d
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem witnessPrimes : ∀ i < 46, (readNode (witnessNodes[i]!)).n.Prime :=
  primesChecked (fun i => witnessNodes[i]!) 46 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem first : IsTerm 11155511521212511555111 :=
  checkedOne witnessPrimes witnessValues (fun i => witnessRows[i]!) 0 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem second : IsTerm 11851585158585158515811 :=
  checkedOne witnessPrimes witnessValues (fun i => witnessRows[i]!) 1 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem third : IsTerm 70009770799099707790007 :=
  checkedOne witnessPrimes witnessValues (fun i => witnessRows[i]!) 2 (by decide)

end A376118TwentyThree

namespace OMA.R_oeis_a376118_R1_H4_R1_H3_R1

open OMA.S_oeis_a376118

/-- No other length-23 term has exactly three distinct digits. -/
def H1 : Prop :=
  ∀ p : ℕ, IsTerm p → (Nat.digits 10 p).length = 23 →
    (Nat.digits 10 p).toFinset.card = 3 →
    p = 11155511521212511555111 ∨ p = 11851585158585158515811 ∨ p = 70009770799099707790007

/-- Length-23 patterns with four through six classes cannot contribute a term. -/
def H2 : Prop :=
  ∀ p : ℕ, (Nat.digits 10 p).length = 23 →
    4 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 6 → ¬ IsTerm p

/-- Length-23 patterns with at least seven classes cannot contribute a term. -/
def H3 : Prop :=
  ∀ p : ℕ, (Nat.digits 10 p).length = 23 → 7 ≤ (Nat.digits 10 p).toFinset.card → ¬ IsTerm p

private theorem witnessDigits :
    ((Nat.digits 10 11155511521212511555111).length = 23 ∧ 3 ≤ (Nat.digits 10 11155511521212511555111).toFinset.card) ∧
    ((Nat.digits 10 11851585158585158515811).length = 23 ∧ 3 ≤ (Nat.digits 10 11851585158585158515811).toFinset.card) ∧
    ((Nat.digits 10 70009770799099707790007).length = 23 ∧ 3 ≤ (Nat.digits 10 70009770799099707790007).toFinset.card) := by decide

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376118_R1_H4_R1.H3 := by
  intro hthree hmiddle hlarge
  change Set.ncard {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧
    3 ≤ (Nat.digits 10 p).toFinset.card} = 3
  let known : Finset ℕ := {11155511521212511555111, 11851585158585158515811, 70009770799099707790007}
  have exactSet : {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧
      3 ≤ (Nat.digits 10 p).toFinset.card} = (known : Set ℕ) := by
    ext p
    simp only [Set.mem_setOf_eq, Finset.mem_coe, known, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hlen, hcard⟩
      by_cases h3 : (Nat.digits 10 p).toFinset.card = 3
      · exact hthree p hp hlen h3
      by_cases h6 : (Nat.digits 10 p).toFinset.card ≤ 6
      · exact (hmiddle p hlen (by omega) h6 hp).elim
      · exact (hlarge p hlen (by omega) hp).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨A376118TwentyThree.first, witnessDigits.1⟩
      · exact ⟨A376118TwentyThree.second, witnessDigits.2.1⟩
      · exact ⟨A376118TwentyThree.third, witnessDigits.2.2⟩
  rw [exactSet, Set.ncard_coe_finset]
  decide

end OMA.R_oeis_a376118_R1_H4_R1_H3_R1
