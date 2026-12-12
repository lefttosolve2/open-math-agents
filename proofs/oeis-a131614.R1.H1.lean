import OMAReductions.R_oeis_a131614_R1

-- Original packed verifier: @TerryFYL, lefttosolve2/open-math-agents PR 142552, commit 2c36011962805f5f36180daf52ca2eb88af2acac.
-- Adapted here for digit 8 with new lane precisions for all 239 blocks.

/-! # A decimal digit in a finite range of powers of three

For a block of exponents, encode several residues in one natural number, with four bits
per decimal digit and one extra nibble between lanes. Adding 6 to a nibble before
binary addition makes its outgoing carry agree with decimal addition. The XOR of the
two summands and their sum recovers the carries. Subtracting the bias precisely where
there was no carry gives decimal digits. The proof of raw_cons establishes this
identity for one digit, and raw_chunk and add_rows extend it to all lanes.

The main sweep advances two exponents at a time. For a decimal digit d and
incoming carry c in {0,...,8}, (15*d+c)/16 and (9*d+c)/10 have the same integer
quotient. Correcting the low nibble gives the decimal remainder. The proof of
raw9_cons verifies the identity and the guard nibble isolates adjacent lanes.
Even and odd exponents have separate seeds.

A valid digit is 8 exactly when its highest bit is set and its lowest bit is clear. A carry
into a reserved guard bit records the existence of such a digit within each lane.
The precision in each lane is an optimization parameter. Both the binary arithmetic
and the coverage of every exponent in the stated interval are checked by the kernel.
The final digit-position implication is adapted from the merged parent reduction.
-/


namespace EightDigits

def flags (u h b z : ℕ) : ℕ := (((z ^^^ h ^^^ b) >>> 4) &&& u)
def raw (u a b c : ℕ) : ℕ :=
  let h := a + 6*u
  let z := h+b+c
  z-6*(u-flags u h b z)

theorem split_and (v u : ℕ) :
    v &&& (16*u+1) = 16*((v>>>4) &&& u)+v%2 := by
  let t := v &&& (16*u+1)
  have hi : t / 16 = (v>>>4) &&& u := by
    have sh : t >>> 4 = t / 16 := Nat.shiftRight_eq_div_pow t 4
    rw [←sh]
    change (v &&& (16*u+1)) >>> 4 = _
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow (16*u+1)]
    congr 1
    omega
  have low : t % 16 = v%2 := by
    change (v &&& (16*u+1)) % 2^4 = _
    rw [Nat.and_mod_two_pow]
    have e : (16*u+1)%2^4=1 := by omega
    rw [e,Nat.and_one_is_mod]
    omega
  have join := Nat.mod_add_div t 16
  change t = _
  omega

private theorem xor_carry (H b c : ℕ) (hc : c ≤ 1) :
    ((H+b+c) ^^^ H ^^^ b)%2=c := by
  change ((H+b+c) ^^^ H ^^^ b)%2^1=c
  rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
  norm_num
  have hH : H%2=0 ∨ H%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  have cz : c=0 ∨ c=1 := by omega
  have es : (H+b+c)%2=(H%2+b%2+c)%2 := by omega
  rw [es]
  rcases hH with hH|hH <;> rcases hb with hb|hb <;> rcases cz with rfl|rfl <;>
    simp [hH,hb]

/-- Peeling the low nibble recovers exactly one decimal addition and its carry. -/
theorem raw_cons (u a b x y c : ℕ) (hx : x < 10) (hy : y < 10) (hc : c ≤ 1) :
    raw (16*u+1) (16*a+x) (16*b+y) c =
      16*raw u a b ((x+y+c)/10)+(x+y+c)%10 := by
  let H := a+6*u
  let carry := (x+y+c)/10
  let Z := H+b+carry
  let low := (x+y+c+6)%16
  have cs : carry ≤ 1 := by dsimp [carry]; omega
  have eqc : (x+y+c+6)/16=carry := by dsimp [carry]; omega
  have llo : low<16 := Nat.mod_lt _ (by decide)
  have hH : 16*a+x+6*(16*u+1)=16*H+(x+6) := by dsimp [H];ring
  have hZ : 16*H+(x+6)+(16*b+y)+c=16*Z+low := by
    dsimp [Z,low]; omega
  have shi (w d : ℕ) (hd : d < 16) : (16*w+d) >>> 4=w := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have f : flags (16*u+1) (16*H+(x+6)) (16*b+y) (16*Z+low) =
      16*flags u H b Z + carry := by
    unfold flags
    rw [Nat.shiftRight_xor_distrib,Nat.shiftRight_xor_distrib,shi _ _ llo,
      shi _ _ (by omega),shi _ _ (by omega),split_and]
    rw [xor_carry H b carry cs]
  have fl : flags u H b Z ≤ u := Nat.and_le_right
  have d : (16*u+1)-(16*flags u H b Z+carry) = 16*(u-flags u H b Z)+(1-carry) := by omega
  have big : 6*(u-flags u H b Z) ≤ Z := by dsimp [Z,H]; omega
  have small : low=6*(1-carry)+(x+y+c)%10 := by dsimp [low,carry];omega
  dsimp only [raw]
  rw [hH,hZ,f,d]
  change 16*Z+low-6*(16*(u-flags u H b Z)+(1-carry)) =
    16*(Z-6*(u-flags u H b Z))+(x+y+c)%10
  omega

def ones : ℕ → ℕ
  | 0 => 0
  | d+1 => 16*ones d+1

def encode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => 16*encode d (a/10)+a%10

theorem encode_lt (d a : ℕ) : encode d a < 16^d := by
  induction d generalizing a with
  | zero => simp [encode]
  | succ d ih =>
    have := ih (a/10)
    simp only [encode,pow_succ]
    omega

theorem ones_add (d j : ℕ) : ones (d+j) = 16^d * ones j + ones d := by
  induction d with
  | zero => simp [ones]
  | succ d ih =>
    rw [Nat.succ_add,ones,ih,ones,pow_succ]
    ring

theorem raw_chunk (d u A B a b c : ℕ) (ha : a < 10^d) (hb : b < 10^d) (hc : c ≤ 1) :
    raw (16^d*u+ones d) (16^d*A+encode d a) (16^d*B+encode d b) c =
    16^d*raw u A B ((a+b+c)/10^d)+encode d (a+b+c) := by
  induction d generalizing a b c with
  | zero =>
    have za : a=0 := by simpa using ha
    have zb : b=0 := by simpa using hb
    simp [za,zb,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    have hb' : b/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hb)
    let k := (a%10+b%10+c)/10
    have hk : k ≤ 1 := by dsimp [k];omega
    have carry : a/10+b/10+k = (a+b+c)/10 := by dsimp [k];omega
    have unit : (a%10+b%10+c)%10 = (a+b+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,aux,raw_cons _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hc]
    change 16*raw (16^d*u+ones d) (16^d*A+encode d (a/10)) (16^d*B+encode d (b/10)) k + _ = _
    rw [ih _ _ _ ha' hb' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

end EightDigits

namespace EightDigits
def lane (d : ℕ) := 16^(d+1)
def keep (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lane d * keep d n + (16^d-1)
def pack (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => lane d*pack d xs+encode d x
def sizeU (d n : ℕ) := ones ((d+1)*n)

private theorem shift_s (n A a : ℕ) (ha : a<2^n) : (2^n*A+a)>>>n=A := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity : 0<2^n),
    Nat.div_eq_of_lt ha,Nat.add_zero]

theorem and_split (n A B a b : ℕ) (ha:a<2^n) (hb:b<2^n) :
    (2^n*A+a) &&& (2^n*B+b) = 2^n*(A &&& B)+(a &&& b) := by
  let t := (2^n*A+a) &&& (2^n*B+b)
  have hi : t / 2^n = A &&& B := by
    rw [←Nat.shiftRight_eq_div_pow]
    dsimp only [t]
    rw [Nat.shiftRight_and_distrib,shift_s _ _ _ ha,shift_s _ _ _ hb]
  have lo : t % 2^n = a &&& b := by
    dsimp only [t]
    rw [Nat.and_mod_two_pow]
    simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have h := Nat.mod_add_div t (2^n)
  rw [hi,lo,add_comm] at h
  exact h.symm

theorem encode_mod (d a : ℕ) : encode d (a%(10^d)) = encode d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have h1 : (a%10^(d+1))/10 = (a/10)%(10^d) := by
      rw [pow_succ,Nat.mul_comm (10^d), Nat.mod_mul_right_div_self]
    have h2 : a%10^(d+1)%10=a%10 := Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact dvd_mul_left ..)
    simp only [encode,h1,h2,ih]

theorem encode_small (d a : ℕ) (ha : a < 10^d) : encode (d+1) a = encode d a := by
  induction d generalizing a with
  | zero =>
    have za : a=0 := by simpa using ha
    subst a
    rfl
  | succ d ih =>
    have lt : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*encode (d+1) (a/10) + a%10 = 16*encode d (a/10) + a%10
    rw [ih _ lt]

theorem encode_low (d a : ℕ) : encode (d+1) a % 16^d = encode d a := by
  induction d generalizing a with
  | zero => simp [encode] <;> omega
  | succ d ih =>
    change (16*encode (d+1) (a/10) + a%10) % 16^(d+1) = 16*encode d (a/10) + a%10
    have lt : a%10<16 := by omega
    have mod : (a%10)%16=a%10 := Nat.mod_eq_of_lt lt
    have div : (a%10)/16=0 := Nat.div_eq_of_lt lt
    let w := encode (d+1) (a/10)
    have lo : (16*w+a%10)%16=a%10 := by omega
    have hi : (16*w+a%10)/16=w := by omega
    rw [pow_succ,Nat.mul_comm (16^d),Nat.mod_mul,lo,hi]
    change a%10+16*(encode (d+1) (a/10)%16^d)=_
    rw [ih]
    omega

def addPack (d n a b : ℕ) : ℕ := raw (sizeU d n) a b 0 &&& keep d n

theorem add_cons (d n A B a b : ℕ) (ha : a<10^d) (hb : b<10^d) :
    addPack d (n+1) (lane d*A+encode d a) (lane d*B+encode d b) =
      lane d * addPack d n A B + encode d (a+b) := by
  have cap : 0<10^d := by positivity
  have a1 : a<10^(d+1) := by rw [pow_succ];omega
  have b1 : b<10^(d+1) := by rw [pow_succ];omega
  have small : (a+b+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have rep : sizeU d (n+1) = lane d*sizeU d n+ones (d+1) := by
    unfold sizeU lane; rw [Nat.mul_succ, Nat.add_comm ((d+1)*n),ones_add]
  have sh : lane d=2^(4*(d+1)) := by rw [pow_mul];rfl
  have enc := encode_lt (d+1) (a+b)
  have low : 16^d-1<lane d := by dsimp [lane];rw [pow_succ];omega
  simp only [addPack,rep,keep,lane]
  rw [←encode_small d a ha,←encode_small d b hb,
    raw_chunk (d+1) _ A B a b 0 a1 b1 (by decide),small,Nat.add_zero]
  change (lane d*raw (sizeU d n) A B 0 + encode (d+1) (a+b)) &&&
    (lane d*keep d n+(16^d-1)) = lane d*(raw (sizeU d n) A B 0 &&& keep d n) + encode d (a+b)
  rw [sh, and_split _ _ _ _ _ (by simpa only [←sh,lane] using enc) (by rwa [←sh])]
  congr 1
  have bin : 16^d=2^(4*d) := by rw [pow_mul];rfl
  rw [bin,Nat.and_two_pow_sub_one_eq_mod,←bin,encode_low]


theorem add_cons_any (d n A B a b : ℕ) :
    addPack d (n+1) (lane d*A+encode d a) (lane d*B+encode d b) =
      lane d * addPack d n A B + encode d (a+b) := by
  have pos : 0<10^d := by positivity
  have h := add_cons d n A B (a%(10^d)) (b%(10^d)) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  rw [encode_mod,encode_mod] at h
  rw [←encode_mod d (a%(10^d)+b%(10^d)),←Nat.add_mod,encode_mod] at h
  exact h

theorem add_rows (d : ℕ) (xs ys : List ℕ) (h : xs.length = ys.length) :
    addPack d xs.length (pack d xs) (pack d ys) = pack d (xs.zipWith (·+·) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack,addPack,keep]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have hh : xs.length=ys.length := by simpa using h
      simp only [List.length_cons,pack,List.zipWith_cons_cons]
      rw [add_cons_any, ih ys hh]

theorem triple_rows (d : ℕ) (xs : List ℕ) :
    addPack d xs.length (pack d xs) (addPack d xs.length (pack d xs) (pack d xs)) =
      pack d (xs.map (3*·)) := by
  rw [add_rows d xs xs rfl,add_rows d xs _ (by simp)]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.zipWith_cons_cons,List.map_cons,ih];congr 1 <;> omega
end EightDigits

namespace EightDigits

def hits (u x : ℕ) := ((x ^^^ u) &&& (x>>>3)) &&& u
def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=8 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb:b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=8 then 1 else 0 := by
  let x:=16*A+b
  have x4 : x>>>4=A := by rw [Nat.shiftRight_eq_div_pow];dsimp [x];omega
  have x3 : x>>>3=2*A+b/8 := by rw [Nat.shiftRight_eq_div_pow];dsimp [x];omega
  have mid : (x>>>3)>>>4=A>>>3 := by
    rw [←x4,←Nat.shiftRight_add,←Nat.shiftRight_add]
  have ul : ((16*u+1)>>>4) = u := by rw [Nat.shiftRight_eq_div_pow]; omega
  have lo : ((x ^^^ (16*u+1)) &&& (x>>>3)) % 2 = if b=8 then 1 else 0 := by
    change ((x ^^^ (16*u+1)) &&& (x>>>3)) % 2^1 = _
    rw [Nat.and_mod_two_pow,Nat.xor_mod_two_pow,x3]
    have s : x%2=b%2 := by dsimp [x];omega
    have t : (2*A+b/8)%2=b/8 := by omega
    have w : (16*u+1)%2=1 := by omega
    change (x%2 ^^^ ((16*u+1)%2)) &&& ((2*A+b/8)%2) = _
    rw [s,t,w]
    interval_cases b <;> decide
  change ((x ^^^ (16*u+1)) &&& (x>>>3)) &&& (16*u+1) = _
  rw [split_and,Nat.shiftRight_and_distrib,Nat.shiftRight_xor_distrib,x4,ul,mid,lo]
  rfl

theorem hits_chunk (d u A a : ℕ) :
    hits (16^d*u+ones d) (16^d*A+encode d a) = 16^d*hits u A+marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode,marks]
    rw [aux,aux,hits_cons _ _ _ (Nat.mod_lt _ (by decide)),ih,pow_succ]
    ring

theorem mark_lt (d a : ℕ) : marks d a < 16^d := by
  induction d generalizing a with
  | zero => simp [marks]
  | succ d ih =>
    have h := ih (a/10)
    simp only [marks,pow_succ]
    split <;> omega

theorem mark_small (d a : ℕ) (ha:a<10^d) : marks (d+1) a=marks d a := by
  induction d generalizing a with
  | zero =>
    have z : a=0 := by simpa using ha
    subst a;rfl
  | succ d ih =>
    have h : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*marks (d+1) (a/10)+_=16*marks d (a/10)+_
    rw [ih _ h]

theorem mark_witness (d a : ℕ) (h : marks d a ≠ 0) :
    ∃ j<d, a/10^j%10=8 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=8
    · exact ⟨0,by omega,by simpa using z⟩
    · have hh : marks d (a/10)≠0 := by simpa [marks,z] using h
      obtain ⟨j,hj,w⟩ := ih _ hh
      refine ⟨j+1,by omega,?_⟩
      rw [Nat.div_div_eq_div_mul] at w
      simpa [pow_succ,Nat.mul_comm] using w

def guards (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lane d*guards d n+16^d
def tagged (d n x : ℕ) := (hits (sizeU d n) x + keep d n) &&& guards d n

theorem tagged_cons (d n A a : ℕ) (ha:a<10^d) :
    tagged d (n+1) (lane d*A+encode d a) =
      lane d*tagged d n A + ((marks d a+(16^d-1)) &&& 16^d) := by
  have rep : sizeU d (n+1) = 16^(d+1)*sizeU d n+ones (d+1) := by
    unfold sizeU; rw [Nat.mul_succ, Nat.add_comm ((d+1)*n),ones_add]
  have sh : lane d=2^(4*(d+1)) := by rw [pow_mul];rfl
  simp only [tagged,keep,guards,rep,lane]
  rw [←encode_small d a ha,hits_chunk,mark_small d a ha]
  have e (h m k z : ℕ) : 16^(d+1)*h+m+(16^(d+1)*k+z)=16^(d+1)*(h+k)+(m+z) := by ring
  rw [e]
  change (lane d*(_+_)+(marks d a+(16^d-1))) &&& (lane d*guards d n+16^d) = _
  rw [sh,and_split]
  · rw [←sh];rfl
  · have h := mark_lt d a
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have hp : 0 < 16^d := by positivity
    omega

theorem tagged_sound (d : ℕ) (xs : List ℕ)
    (valid : tagged d xs.length (pack d xs) = guards d xs.length) :
    ∀ a ∈ xs, ∃ j<d, a/10^j%10=8 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := tagged_cons d xs.length (pack d xs) (a%(10^d)) (Nat.mod_lt _ (by positivity))
    rw [encode_mod] at h
    simp only [List.length_cons,pack,h,guards] at valid
    let t := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    have ht : t ≤ 16^d := Nat.and_le_right
    have linePos : 0 < lane d := by dsimp [lane];positivity
    have p : 16^d < lane d := by
      dsimp [lane];rw [pow_succ]
      have hp : 0<16^d := by positivity
      omega
    have tail : tagged d xs.length (pack d xs) = guards d xs.length := by
      have z := congrArg (fun x => x/lane d) valid
      change (lane d*_+t)/lane d=(_+_)/lane d at z
      rw [Nat.mul_add_div linePos,Nat.div_eq_of_lt (lt_of_le_of_lt ht p),
        Nat.mul_add_div linePos,Nat.div_eq_of_lt p] at z
      simpa using z
    rw [tail] at valid
    have tl : t=16^d := Nat.add_left_cancel valid
    have hn : marks d (a%10^d) ≠ 0 := by
      intro hz
      change (marks d (a%10^d)+(16^d-1)) &&& 16^d=16^d at tl
      rw [hz,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
        Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self] at tl
      exact (pow_ne_zero _ (by decide : 2≠0)) tl.symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl|rest
    · obtain ⟨j,hj,w⟩ := mark_witness d (x%10^d) hn
      refine ⟨j,hj,?_⟩
      have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
      rw [ds,Nat.mod_mul_right_div_self] at w
      have dv : 10 ∣ 10^(d-j) := by
        exact dvd_pow_self _ (by omega)
      rwa [Nat.mod_mod_of_dvd _ dv] at w
    · exact ih tail _ rest

end EightDigits

namespace EightDigits

def forceN {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | k+1 => f (k+1)
theorem forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceN v f = f v := by cases v <;> rfl

def modular (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%m
  | f+1,b,e =>
    if e=0 then 1%m else
      forceN ((b*b)%m) fun t => forceN (modular m f t (e/2)) fun z =>
        if e%2=1 then (z*b)%m else z

def enc3 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,r => forceN (r/1000) fun q =>
    (enc3 k q <<< 12) + (r%10 + 16*((r/10)%10)+256*((r/100)%10))

def seeds (groups width modulus jump : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => forceN ((r*jump)%modulus) fun q =>
    (seeds groups width modulus jump n q <<< width) + enc3 groups r

def plusFast (u mask a b : ℕ) : ℕ :=
  forceN (a+6*u) fun h =>
  forceN (h+b) fun z =>
  (z - 6*(u-(((z ^^^ h ^^^ b)>>>4) &&& u))) &&& mask

def sweep (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | t+1,x =>
    (((((x ^^^ u) &&& (x>>>3) &&& u) + mask) &&& guard) == guard) &&
      forceN (plusFast u mask x (plusFast u mask x x)) (sweep u mask guard t)

def blockTest (start widthCount stride groups : ℕ) : Bool :=
  let d := 3*groups
  let w := 4*(d+1)
  forceN (10^d) fun modulus =>
  forceN (2^w) fun b =>
  forceN (2^(w*widthCount)-1) fun hi =>
  forceN (hi/(b-1)) fun rep =>
  forceN (hi/15) fun u =>
  forceN (16^d) fun top =>
  forceN (rep*top) fun guard =>
  forceN (rep*(top-1)) fun mask =>
  forceN (modular modulus 32 3 stride) fun jump =>
  forceN (modular modulus 32 3 start) fun r =>
  forceN (seeds groups w modulus jump widthCount r) fun x =>
    sweep u mask guard stride x

end EightDigits

namespace EightDigits

theorem modular_spec (m f b e : ℕ) (h : e<2^f) : modular m f b e = b^e%m := by
  induction f generalizing b e with
  | zero =>
    have : e=0 := by simpa using h
    subst e;simp [modular]
  | succ f ih =>
    have he : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [modular,forceN_eq]
    by_cases z : e=0
    · simp [z]
    rw [if_neg z,ih _ _ he]
    have lift : ((b*b)%m)^(e/2) ≡ (b*b)^(e/2) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    by_cases parity : e%2=1
    · rw [if_pos parity]
      have ev : 2*(e/2)+1=e := by omega
      have useful : ((((b*b)%m)^(e/2))%m)*b ≡ (b*b)^(e/2)*b [MOD m] :=
        ((Nat.mod_modEq _ _).trans lift).mul_right b
      rw [show (b*b)^(e/2)*b=b^e by rw [←pow_two,←pow_mul,←pow_succ,ev]] at useful
      exact useful
    · rw [if_neg parity]
      have ev : 2*(e/2)=e := by omega
      rw [←pow_two,←pow_mul,ev] at lift
      simpa only [Nat.ModEq,pow_two] using lift

theorem encode_blocks (a j d : ℕ) :
    encode (j+d) a = 16^j*encode d (a/10^j)+encode j a := by
  induction j generalizing a with
  | zero => simp [encode]
  | succ j ih =>
    rw [Nat.succ_add,encode,ih,encode,Nat.div_div_eq_div_mul]
    rw [show 10*10^j=10^(j+1) by ring,pow_succ (16:ℕ)]
    ring

theorem enc3_spec (g r : ℕ) : enc3 g r = encode (3*g) r := by
  induction g generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [enc3,forceN_eq,ih,Nat.mul_succ]
    rw [Nat.add_comm (3*k) 3,encode_blocks,Nat.shiftLeft_eq]
    simp only [encode]
    norm_num [Nat.div_div_eq_div_mul]
    ring

def geom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*geom b n+1
theorem geom_id (b n : ℕ) (hb : 1 < b) : (b-1)*geom b n+1=b^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,pow_succ,←ih]
    have h : b-1+1=b := by omega
    nlinarith
theorem geom_closed (b n : ℕ) (hb : 1 < b) : (b^n-1)/(b-1)=geom b n := by
  rw [←geom_id b n hb,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)
theorem ones_geom (t : ℕ) : ones t=geom 16 t := by induction t with
  | zero => rfl
  | succ n ih => simp [ones,geom,ih]
theorem keep_geom (d n : ℕ) : keep d n=geom (lane d) n*(16^d-1) := by
  induction n with
  | zero => simp [keep,geom]
  | succ n ih => rw [keep,geom,ih];ring
theorem guards_geom (d n : ℕ) : guards d n=geom (lane d) n*(16^d) := by
  induction n with
  | zero => simp [guards,geom]
  | succ n ih => rw [guards,geom,ih];ring

def rows (base stride n : ℕ) : List ℕ :=
  (List.range n).map (fun j => 3^(base+j*stride))

theorem rows_cons (base stride n : ℕ) :
    rows base stride (n+1) = 3^base :: rows (base+stride) stride n := by
  unfold rows
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [zero_mul,add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  change 3^(base+(j+1)*stride)=3^(base+stride+j*stride)
  congr 1;ring

theorem seeds_spec (g base stride n : ℕ) :
    seeds g (4*(3*g+1)) (10^(3*g)) (3^stride%10^(3*g)) n (3^base%10^(3*g)) =
      pack (3*g) (rows base stride n) := by
  induction n generalizing base with
  | zero => simp [seeds,rows,pack]
  | succ n ih =>
    rw [rows_cons,pack,seeds,forceN_eq,enc3_spec,encode_mod,←Nat.mul_mod,←pow_add,ih]
    rw [Nat.shiftLeft_eq]
    have e : 2^(4*(3*g+1))=lane (3*g) := by rw [pow_mul];rfl
    rw [e,Nat.mul_comm]
end EightDigits

namespace EightDigits

theorem plusFast_eq (d n a b : ℕ) : plusFast (sizeU d n) (keep d n) a b=addPack d n a b := by
  simp only [plusFast,forceN_eq,addPack,raw,flags,Nat.add_zero]

theorem sweep_sound (d t : ℕ) (xs : List ℕ)
    (pass : sweep (sizeU d xs.length) (keep d xs.length) (guards d xs.length) t (pack d xs)=true) :
    ∀ l<t, ∀ a ∈ xs, ∃ j<d, (3^l*a)/10^j%10=8 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep,forceN_eq,Bool.and_eq_true,beq_iff_eq,plusFast_eq,triple_rows] at pass
    intro l hl a ha
    cases l with
    | zero =>
      simpa using tagged_sound d xs pass.1 a ha
    | succ l =>
      let ys := xs.map (3*·)
      have hlen : ys.length=xs.length := by simp [ys]
      have go : sweep (sizeU d ys.length) (keep d ys.length) (guards d ys.length) t (pack d ys)=true := by
        rw [hlen]
        exact pass.2
      have mem : 3*a ∈ ys := List.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨j,hj,dig⟩ := ih ys go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

theorem blockTest_sound (start W T groups : ℕ) (hstart : start<2^32) (hT : T<2^32)
    (pass : blockTest start W T groups=true) {k : ℕ} (lo : start≤k) (hi : k<start+W*T) :
    ∃ j < 3*groups, (3^k)/10^j%10=8 := by
  let d := 3*groups
  let w := 4*(d+1)
  have eb : 2^w=lane d := by dsimp [w,lane];rw [pow_mul];rfl
  have el : 1<lane d := by dsimp [lane];exact Nat.one_lt_pow (by omega) (by decide)
  have ebig : 2^(w*W)=lane d^W := by rw [pow_mul,eb]
  have eU : (2^(w*W)-1)/15=sizeU d W := by
    have e : w*W=4*((d+1)*W) := by dsimp [w];ring
    rw [e,pow_mul]
    change (16^((d+1)*W)-1)/(16-1)=ones ((d+1)*W)
    rw [geom_closed _ _ (by decide),ones_geom]
  have rep : (2^(w*W)-1)/(2^w-1)=geom (lane d) W := by
    rw [ebig,eb];exact geom_closed _ _ el
  simp only [blockTest, forceN_eq] at pass
  change sweep ((2^(w*W)-1)/15)
    (((2^(w*W)-1)/(2^w-1))*(16^d-1)) (((2^(w*W)-1)/(2^w-1))*16^d)
    T (seeds groups w (10^d) (modular (10^d) 32 3 T) W (modular (10^d) 32 3 start))=true at pass
  rw [eU,rep,←keep_geom,←guards_geom,modular_spec _ _ _ _ hT,modular_spec _ _ _ _ hstart] at pass
  change sweep (sizeU (3*groups) W) (keep (3*groups) W) (guards (3*groups) W) T
    (seeds groups (4*(3*groups+1)) (10^(3*groups)) (3^T%10^(3*groups)) W (3^start%10^(3*groups)))=true at pass
  rw [seeds_spec] at pass
  have suffix : (rows start T W).length=W := by simp [rows]
  rw [← suffix] at pass
  have tpos : 0<T := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hi;omega
  have upper : k-start<W*T := by omega
  have jBound : (k-start)/T<W := (Nat.div_lt_iff_lt_mul tpos).2 upper
  have rBound : (k-start)%T<T := Nat.mod_lt _ tpos
  have mem : 3^(start+(k-start)/T*T) ∈ rows start T W := by
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr jBound,rfl⟩
  have ex := sweep_sound (3*groups) T (rows start T W) (by simpa [rows] using pass) _ rBound _ mem
  have e : (k-start)%T+(start+(k-start)/T*T)=k := by
    have z := Nat.mod_add_div (k-start) T
    rw [Nat.mul_comm T] at z
    omega
  simpa only [←pow_add,e] using ex

end EightDigits

namespace EightDigits

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=8 := by
  have hn : marks d (a%10^d) ≠ 0 := by
    intro zero
    apply h
    rw [zero,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  obtain ⟨j,hj,w⟩ := mark_witness d (a%10^d) hn
  refine ⟨j,hj,?_⟩
  have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
  rw [ds,Nat.mod_mul_right_div_self] at w
  rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d-j≠0))] at w

end EightDigits

namespace EightDigits

theorem add_piece (d u m A B a b : ℕ) :
   (raw (lane d*u+ones (d+1)) (lane d*A+encode d a) (lane d*B+encode d b) 0 &&&
     (lane d*m+(16^d-1))) = lane d*(raw u A B 0 &&& m)+encode d (a+b) := by
  let M := 10^d
  have mp : 0<M := by dsimp [M];positivity
  have a1 : a%M<10^d := Nat.mod_lt _ mp
  have b1 : b%M<10^d := Nat.mod_lt _ mp
  have big : 0<10^d := by positivity
  have ab0 : (a%M+b%M+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have ea : a%M<10^(d+1) := by rw [pow_succ];omega
  have eb : b%M<10^(d+1) := by rw [pow_succ];omega
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  have ha : encode d a=encode (d+1) (a%M) := by rw [encode_small _ _ a1];exact (encode_mod d a).symm
  have hb : encode d b=encode (d+1) (b%M) := by rw [encode_small _ _ b1];exact (encode_mod d b).symm
  rw [ha,hb]
  simp only [lane]
  change (raw (16^(d+1)*u+ones (d+1)) _ _ 0 &&& _) = _
  rw [raw_chunk (d+1) u A B _ _ 0 ea eb (by decide),ab0,Nat.add_zero]
  change (lane d*raw u A B 0+encode (d+1) (a%M+b%M)) &&& (lane d*m+(16^d-1)) = lane d*(raw u A B 0 &&& m)+encode d (a+b)
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,←encode_mod d (a%M+b%M)]
    change encode d ((a%10^d+b%10^d)%10^d)=_
    rw [←Nat.add_mod,encode_mod]
  · simpa only [←sh,lane] using encode_lt (d+1) (a%M+b%M)
  · calc
      16^d-1 < 16^d := Nat.sub_lt (by positivity) (by decide)
      _ ≤ 2^(4*(d+1)) := by rw [←sh,lane,pow_succ];omega

theorem tag_piece (d u m g A a : ℕ) :
  ((hits (lane d*u+ones (d+1)) (lane d*A+encode d a) + (lane d*m+(16^d-1))) &&& (lane d*g+16^d)) =
   lane d*((hits u A + m) &&& g)+ ((marks d (a%10^d)+(16^d-1)) &&& 16^d) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  rw [ha]
  simp only [lane]
  change (hits (16^(d+1)*u+ones (d+1)) _ + _) &&& _ = _
  rw [hits_chunk,mark_small _ _ bound]
  have e (h k z t : ℕ) : 16^(d+1)*h+k+(16^(d+1)*z+t)=16^(d+1)*(h+z)+(k+t) := by ring
  change (16^(d+1)*_+_+(16^(d+1)*_+_)) &&& _=_
  rw [e]
  change (lane d*_+(marks d (a%10^d)+(16^d-1))) &&& (lane d*g+16^d)=lane d*((hits u A+m) &&& g)+((marks d (a%10^d)+(16^d-1)) &&& 16^d)
  rw [sh,and_split]
  · have h:=mark_lt d (a%10^d)
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have h : 0<16^d := by positivity
    omega

abbrev Lanes := List (ℕ × ℕ)
def vunits : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vunits t+ones (d+1)
def vmask : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vmask t+(16^d-1)
def vguards : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vguards t+16^d
def vpack : Lanes → ℕ
  | [] => 0
  | (d,a)::t => lane d*vpack t+encode d a
def vscale (k : ℕ) (t : Lanes) : Lanes := t.map (fun (d,a) => (d,k*a))

theorem vadd (t : Lanes) (j k : ℕ) :
    plusFast (vunits t) (vmask t) (vpack (vscale j t)) (vpack (vscale k t)) =
    vpack (vscale (j+k) t) := by
  simp only [plusFast,forceN_eq]
  change raw (vunits t) (vpack (vscale j t)) (vpack (vscale k t)) 0 &&& vmask t = _
  induction t with
  | nil => simp [vpack,vunits,vmask,vscale]
  | cons h t ih =>
    obtain ⟨d,a⟩:=h
    simp only [vunits,vmask,vscale,List.map_cons,vpack] at *
    rw [add_piece,ih,add_mul]

theorem vscale_one (t : Lanes) : vscale 1 t=t := by simp [vscale]

theorem vtriple (t : Lanes) :
    plusFast (vunits t) (vmask t) (vpack t) (plusFast (vunits t) (vmask t) (vpack t) (vpack t)) =
      vpack (vscale 3 t) := by
  have dbl := vadd t 1 1
  rw [vscale_one] at dbl
  rw [dbl]
  have tr := vadd t 1 2
  rw [vscale_one] at tr
  exact tr

end EightDigits

namespace EightDigits

def vg (codes : ℕ) := 20+4*(codes%16)
def vd (codes : ℕ) := 3*vg codes

def vword (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d =>
    (vword f n (c/16) <<< (4*(d+1))) + f d

def vseed (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^240) fun q =>
    (vseed jump n (c/16) q <<< (4*(vd c+1))) + enc3 (vg c) r

def vtest (start W T codes : ℕ) : Bool :=
  forceN (vword (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (vword (fun d => 16^d-1) W codes) fun mask =>
  forceN (vword (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^240) 32 3 T) fun jump =>
  forceN (modular (10^240) 32 3 start) fun r =>
  forceN (vseed jump W codes r) fun x =>
    sweep u mask guard T x
end EightDigits

namespace EightDigits

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=8 := by
  induction t with
  | nil => simp
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    change ((hits (lane d*vunits t+ones (d+1)) (lane d*vpack t+encode d a) +
      (lane d*vmask t+(16^d-1))) &&& (lane d*vguards t+16^d))=lane d*vguards t+16^d at h
    rw [tag_piece] at h
    let l := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    change lane d*vtag t+l=lane d*vguards t+16^d at h
    have hl : l≤16^d := Nat.and_le_right
    have hp : 0<16^d := by positivity
    have hp' : 0<lane d := by dsimp [lane];positivity
    have bound : 16^d<lane d := by rw [lane,pow_succ];omega
    have tail : vtag t=vguards t := by
      have z := congrArg (fun x => x/lane d) h
      change (lane d*_+l)/lane d=(_+_)/lane d at z
      rwa [Nat.mul_add_div hp',Nat.div_eq_of_lt (lt_of_le_of_lt hl bound),
        Nat.mul_add_div hp',Nat.div_eq_of_lt bound,Nat.add_zero,Nat.add_zero] at z
    rw [tail] at h
    have low : l=16^d := Nat.add_left_cancel h
    intro p mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact low_mark_witness (by change l≠0;omega)
    · exact ih tail p rest

theorem vshape (t : Lanes) (s : ℕ) :
    vunits (vscale s t)=vunits t ∧ vmask (vscale s t)=vmask t ∧ vguards (vscale s t)=vguards t := by
  induction t with
  | nil => simp [vscale]
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vscale,List.map_cons,vunits,vmask,vguards] at *
    simp only [ih.1,ih.2.1,ih.2.2,and_self]

theorem vsweep_sound (t : ℕ) (xs : Lanes)
    (pass : sweep (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (3^l*p.2)/10^j%10=8 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep,forceN_eq,Bool.and_eq_true,beq_iff_eq,vtriple] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs pass.1 p hp
    | succ l =>
      have eqs := vshape xs 3
      have go : sweep (vunits (vscale 3 xs)) (vmask (vscale 3 xs)) (vguards (vscale 3 xs)) t (vpack (vscale 3 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,3*p.2)∈vscale 3 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩ := ih (vscale 3 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def vrows (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::vrows T n (c/16) (a+T)

theorem vword_spec (a T n c : ℕ) :
    vword (fun d => (16^(d+1)-1)/15) n c = vunits (vrows T n c a) ∧
    vword (fun d => 16^d-1) n c = vmask (vrows T n c a) ∧
    vword (fun d => 16^d) n c = vguards (vrows T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [vword,forceN_eq,Nat.shiftLeft_eq,vrows,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,e]
    simp only [Nat.mul_comm,and_self]

theorem vseed_spec (a T n c : ℕ) :
    vseed (3^T%10^240) n c (3^a%10^240) = vpack (vrows T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    simp only [vseed,forceN_eq,←Nat.mul_mod,←pow_add,ih,vrows,vpack,enc3_spec,Nat.shiftLeft_eq]
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have bound : vd c≤240 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^240 := pow_dvd_pow 10 bound
    have enc : encode (vd c) (3^a%10^240)=encode (vd c) (3^a) := by
      rw [←encode_mod (vd c) (3^a%10^240),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    rw [bits,Nat.mul_comm]
    exact congrArg (_+·) enc

theorem vrows_mem (a T n c i : ℕ) (h : i<n) :
    ∃ d, (d,3^(a+i*T)) ∈ vrows T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact ⟨vd c,by simp [vrows]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+T) (c/16) i (by omega)
      exact ⟨d,List.mem_cons_of_mem _ (by simpa only [Nat.succ_mul,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm T] using mem)⟩

theorem vtest_sound (a W T c : ℕ) (ha : a<2^32) (ht : T<2^32)
    (pass : vtest a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*T) :
    ∃ j, (3^k)/10^j%10=8 := by
  simp only [vtest,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,vseed_spec] at pass
  have sh := vword_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<T := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hi;omega
  have bound : (k-a)/T<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  obtain ⟨d,mem⟩:=vrows_mem a T W c _ bound
  obtain ⟨j,_,dig⟩:=vsweep_sound T _ pass ((k-a)%T) (Nat.mod_lt _ tpos) _ mem
  have e : (k-a)%T+(a+(k-a)/T*T)=k := by
    have z:=Nat.mod_add_div (k-a) T
    rw [Nat.mul_comm T] at z
    omega
  exact ⟨j,by simpa only [←pow_add,e] using dig⟩

end EightDigits

namespace EightDigits

def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x =>
    (((((x ^^^ u) &&& (x>>>3) &&& u)+mask) &&& guard) == guard) &&
      forceN (forceN (15*x) fun z => (z-6*f9 u x z) &&& mask) (sweep9 u mask guard n)

def seed9 (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^240) fun q =>
    (seed9 jump n (c/16) q <<< (8*(vd c+1))) +
    (enc3 (vg c) ((3*r)%10^240) <<< (4*(vd c+1))) + enc3 (vg c) r

def word9 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d => forceN (f d) fun v =>
    (word9 f n (c/16) <<< (8*(d+1))) + (v <<< (4*(d+1))) + v

def vtest9 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^240) 32 3 (2*T)) fun jump =>
  forceN (modular (10^240) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep9 u mask guard T x

end EightDigits

namespace EightDigits

theorem xor_bound (a b : ℕ) : a ^^^ b ≤ a+b := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simp
    have r := ih ha (b/2)
    have shift : (a ^^^ b)/2 = (a/2) ^^^ (b/2) := by
      change (a ^^^ b)/2^1=_
      rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]
      simp [Nat.shiftRight_eq_div_pow]
    have lo : (a ^^^ b)%2≤a%2+b%2 := by
      change (a ^^^ b)%2^1≤_
      rw [Nat.xor_mod_two_pow]
      norm_num
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;> simp [h,k]
    omega

theorem raw9_cons (u a d c : ℕ) (hd : d<10) (hc : c≤8) :
    raw9 (16*u+1) (16*a+d) c=16*raw9 u a ((9*d+c)/10)+(9*d+c)%10 := by
  let q := (9*d+c)/10
  let Z := 15*a+q
  let low := (15*d+c)%16
  have hq : q≤8 := by dsimp [q];omega
  have eqc : (15*d+c)/16=q := by dsimp [q];omega
  have decomp : 15*(16*a+d)+c=16*Z+low := by dsimp [Z,low];omega
  have sh (x t : ℕ) (ht:t<16) : (16*x+t)>>>4=x := by rw [Nat.shiftRight_eq_div_pow];omega
  have fs : f9 (16*u+1) (16*a+d) (16*Z+low) = 16*f9 u a Z+(d-q) := by
    have hi := sh a d (by omega)
    have zs := sh Z low (Nat.mod_lt _ (by decide))
    unfold f9
    rw [Nat.shiftRight_xor_distrib,hi,zs,split_and,Nat.shiftRight_xor_distrib,hi]
    congr 1
    change ((16*a+d) ^^^ (a ^^^ Z)) % 2^1 = _
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
    change ((16*a+d)%2 ^^^ (a%2 ^^^ (Z%2))) = _
    rw [show (16*a+d)%2=d%2 by omega,show Z%2=(a%2+q%2)%2 by dsimp [Z];omega]
    have close : q=d ∨ q+1=d := by dsimp [q];omega
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one d with k|k <;>
      rcases Nat.mod_two_eq_zero_or_one q with j|j <;>
      simp only [h,k,j] <;> norm_num <;> omega
  have lower : 6*f9 u a Z≤Z := by
    have f : f9 u a Z≤a ^^^ ((a ^^^ Z)>>>4) := Nat.and_le_left
    have h0 := xor_bound a ((a ^^^ Z)>>>4)
    have h1 := xor_bound a Z
    rw [Nat.shiftRight_eq_div_pow] at f h0
    dsimp [Z] at *
    omega
  have unit : low=6*(d-q)+(9*d+c)%10 := by dsimp [low,q];omega
  simp only [raw9,decomp,fs]
  change 16*Z+low-6*(16*f9 u a Z+(d-q))=16*(Z-6*f9 u a Z)+(9*d+c)%10
  omega

theorem raw9_chunk (d u A a c : ℕ) (ha : a<10^d) (hc : c≤8) :
    raw9 (16^d*u+ones d) (16^d*A+encode d a) c =
      16^d*raw9 u A ((9*a+c)/10^d)+encode d (9*a+c) := by
  induction d generalizing a c with
  | zero =>
    have za : a=0 := by simpa using ha
    simp [za,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    let k := (9*(a%10)+c)/10
    have hk : k≤8 := by dsimp [k];omega
    have carry : 9*(a/10)+k=(9*a+c)/10 := by dsimp [k];omega
    have unit : (9*(a%10)+c)%10=(9*a+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,raw9_cons _ _ _ _ (Nat.mod_lt _ (by decide)) hc]
    change 16*raw9 (16^d*u+ones d) (16^d*A+encode d (a/10)) k+_ = _
    rw [ih _ _ ha' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

theorem nine_piece (d u m A a : ℕ) :
  (raw9 (lane d*u+ones (d+1)) (lane d*A+encode d a) 0 &&& (lane d*m+(16^d-1))) =
    lane d*(raw9 u A 0 &&& m)+encode d (9*a) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have big : 0<10^d := by positivity
  have ha : a%10^d<10^(d+1) := by rw [pow_succ];omega
  have hsmall : (9*(a%10^d)+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have enc : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  rw [enc]
  simp only [lane]
  rw [raw9_chunk _ _ _ _ _ ha (by decide),hsmall,Nat.add_zero]
  have sh : 16^(d+1)=2^(4*(d+1)) := by rw [pow_mul];rfl
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,Nat.add_zero,←encode_mod d (9*(a%10^d))]
    have lift : (9*(a%10^d))%10^d=(9*a)%10^d := ((Nat.mod_modEq _ _).mul_left 9)
    rw [lift,encode_mod]
  · rw [←sh];exact encode_lt .. 
  · have pos : 0<16^d := by positivity
    rw [←sh,pow_succ];omega

theorem vnine (t : Lanes) :
    (raw9 (vunits t) (vpack t) 0 &&& vmask t)=vpack (vscale 9 t) := by
  induction t with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vunits,vpack,vmask,vscale,List.map_cons] at *
    rw [nine_piece,ih]

end EightDigits

namespace EightDigits

theorem vsweep9_sound (t : ℕ) (xs : Lanes)
    (pass : sweep9 (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=8 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep9,forceN_eq,Bool.and_eq_true,beq_iff_eq] at pass
    have step : (15*vpack xs-6*f9 (vunits xs) (vpack xs) (15*vpack xs)) &&& vmask xs = vpack (vscale 9 xs) := by
      simpa only [raw9,Nat.add_zero] using vnine xs
    rw [step] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs pass.1 p hp
    | succ l =>
      have eqs := vshape xs 9
      have go : sweep9 (vunits (vscale 9 xs)) (vmask (vscale 9 xs)) (vguards (vscale 9 xs)) t (vpack (vscale 9 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,9*p.2)∈vscale 9 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩:=ih (vscale 9 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def rows9 (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::(vd c,3^(a+1))::rows9 T n (c/16) (a+2*T)

theorem word9_spec (a T n c : ℕ) :
    word9 (fun d => (16^(d+1)-1)/15) n c = vunits (rows9 T n c a) ∧
    word9 (fun d => 16^d-1) n c = vmask (rows9 T n c a) ∧
    word9 (fun d => 16^d) n c = vguards (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+2*T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [word9,forceN_eq,Nat.shiftLeft_eq,rows9,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,dbl,e]
    exact ⟨by ring,by ring,by ring⟩

theorem seed9_spec (a T n c : ℕ) :
    seed9 (3^(2*T)%10^240) n c (3^a%10^240)=vpack (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have bound : vd c≤240 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^240 := pow_dvd_pow 10 bound
    have enc (e : ℕ) : enc3 (vg c) (3^e%10^240)=encode (vd c) (3^e) := by
      rw [enc3_spec];change encode (vd c) _=_
      rw [←encode_mod (vd c) (3^e%10^240),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    have succ3 : (3*(3^a%10^240))%10^240=3^(a+1)%10^240 := by
      rw [Nat.mul_mod_mod,pow_succ' 3 a]
    simp only [seed9,forceN_eq,←Nat.mul_mod,←pow_add,ih,rows9,vpack,Nat.shiftLeft_eq,bits,dbl,succ3,enc]
    ring

theorem rows9_mem (a T n c i e : ℕ) (hi : i<n) (he : e<2) :
    ∃ d, (d,3^(a+i*(2*T)+e)) ∈ rows9 T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have z : e=0 ∨ e=1 := by omega
      rcases z with rfl|rfl <;> exact ⟨vd c,by simp [rows9]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+2*T) (c/16) i (by omega)
      have eqn : a+(i+1)*(2*T)+e=a+2*T+i*(2*T)+e := by ring
      exact ⟨d,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rwa [eqn]))⟩

theorem vtest9_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j, (3^k)/10^j%10=8 := by
  simp only [vtest9,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,seed9_spec] at pass
  have sh:=word9_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<2*T := by
    by_contra! zero
    have z : T=0 := by omega
    simp [z] at hi
    omega
  let q := (k-a)/(2*T)
  let r := (k-a)%(2*T)
  have bound : q<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  have rb : r<2*T := Nat.mod_lt _ tpos
  obtain ⟨d,mem⟩ := rows9_mem a T W c q (r%2) bound (Nat.mod_lt _ (by decide))
  obtain ⟨j,_,dig⟩ := vsweep9_sound T _ pass (r/2) (by omega) _ mem
  have eqn : 2*(r/2)+(a+q*(2*T)+r%2)=k := by
    have z:=Nat.mod_add_div (k-a) (2*T)
    rw [Nat.mul_comm (2*T)] at z
    change r+q*(2*T)=k-a at z
    omega
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=8 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

end EightDigits

namespace EightDigits
private lemma nd (j : ℕ) : ∀ x : ℕ, 8 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 8 := by
  induction j with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      rw [pow_zero, Nat.div_one]
      exact fun h2 => h.1 h2.symm
  | succ j ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      have := ih (x / 10) h.2
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this



def Covers (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → 8 ∈ Nat.digits 10 (3^k)

theorem covers_eight (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  obtain ⟨j,v⟩ := vtest9_sound a W T c ha ht pass l h
  by_contra miss
  exact nd j _ miss v

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi


/- Each hexadecimal digit selects a decimal precision for one lane. Every witness
is verified by checking the actual power residues at all 8,192 offsets in both parity classes. -/

private def prec0 : ℕ := 0x3345565323244345343333423435543453434444354344333434333355433434464354342235342344533233252533644347555233344454433335444535435435354653543344524234534362353434524344333633535354423423432444343442224433444534363435234543373345344434455343423533634533344453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass0 : vtest9 40000 256 8192 prec0=true := by decide +kernel
private theorem cert0 : Covers 40000 4234304 :=
  covers_eight 40000 256 8192 prec0 (by decide) (by decide) pass0

private def prec1 : ℕ := 0x3323424442344534333523245335453444734554354335523434433243443445234246433433433433332444354434455456454233343446254323243433435543324623343435323445432533533432535422623344333234545243334364333335323334335444325245325444343344553334352233333434633444436344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass1 : vtest9 4234304 256 8192 prec1=true := by decide +kernel
private theorem cert1 : Covers 4234304 8428608 :=
  covers_eight 4234304 256 8192 prec1 (by decide) (by decide) pass1

private def prec2 : ℕ := 0x3345443333433334442232234434433443324353243334243343635333543363534332432543343333433434344424634444332452633235544244434344233155332233543335364333445532535242333443453334343323433433434542443424333536537342434533235434544334444553244422534434243354364345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass2 : vtest9 8428608 256 8192 prec2=true := by decide +kernel
private theorem cert2 : Covers 8428608 12622912 :=
  covers_eight 8428608 256 8192 prec2 (by decide) (by decide) pass2

private def prec3 : ℕ := 0x4444425345235453336252444335434334473544345332456233352443642343446245342325334434433233333444434324334442334434332454343446733365443324236533333243342534334433342463633442334353334443643335426333452244244334233443434334542233343433444235243354234363344435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass3 : vtest9 12622912 256 8192 prec3=true := by decide +kernel
private theorem cert3 : Covers 12622912 16817216 :=
  covers_eight 12622912 256 8192 prec3 (by decide) (by decide) pass3

private def prec4 : ℕ := 0x2425366443353333335344534335534363254343334333323437334464334443425233462343334343543434447344394554224344333334445647373334533437345334435344734442433242345345334334454234444333426354333534434333432334234453334343344323323344435334344342434344344324242335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass4 : vtest9 16817216 256 8192 prec4=true := by decide +kernel
private theorem cert4 : Covers 16817216 21011520 :=
  covers_eight 16817216 256 8192 prec4 (by decide) (by decide) pass4

private def prec5 : ℕ := 0x4324335445234354524243334355544463453333323443242434364353443455333473635334433333544353533354343344334433424434346343532432433363544654354223336345444342424433523433444353353534354443534442726533334434454443324245434323435354332634543423333544536353334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass5 : vtest9 21011520 256 8192 prec5=true := by decide +kernel
private theorem cert5 : Covers 21011520 25205824 :=
  covers_eight 21011520 256 8192 prec5 (by decide) (by decide) pass5

private def prec6 : ℕ := 0x3354353543344343324553333544335643554422455333454334343336344453634443544336533444363434525254524345335445653253543337943534323333544334456343335334235433343345346664334333424464444433633533364444452355333444343424334333453532345533443324262333433334454334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass6 : vtest9 25205824 256 8192 prec6=true := by decide +kernel
private theorem cert6 : Covers 25205824 29400128 :=
  covers_eight 25205824 256 8192 prec6 (by decide) (by decide) pass6

private def prec7 : ℕ := 0x3334334344254323544234326543344443232334337344454455453334334434374386333334445443333453326345452434335453234334423466443632444334455334434233452233333333333442253553525442242333334567633336433334455434433433443244974444443333545536235343423744553443533454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass7 : vtest9 29400128 256 8192 prec7=true := by decide +kernel
private theorem cert7 : Covers 29400128 33594432 :=
  covers_eight 29400128 256 8192 prec7 (by decide) (by decide) pass7

private def prec8 : ℕ := 0x3343343353335444343562235333534335334362331343633424535333425344323434344354464334344444335334253335345334453433344436533324434534342533354344523233433535332233244333433544343364634344254542544323443333354744455344443534422432344543322436344353534345353343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass8 : vtest9 33594432 256 8192 prec8=true := by decide +kernel
private theorem cert8 : Covers 33594432 37788736 :=
  covers_eight 33594432 256 8192 prec8 (by decide) (by decide) pass8

private def prec9 : ℕ := 0x4434452545443432322454334334524333533333543443425682353444432245334435453363344446343524443345524444362233437335343354334335335333343343334433433333434333333336333345433333433464533334424244434234432344334334243236433334525434432334435332343583344343443343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass9 : vtest9 37788736 256 8192 prec9=true := by decide +kernel
private theorem cert9 : Covers 37788736 41983040 :=
  covers_eight 37788736 256 8192 prec9 (by decide) (by decide) pass9

private def prec10 : ℕ := 0x4233443433436263435232542332244233334343332333445332533262323444345342444433333646343343633352334342334353345233444333343544433444444433433324534422444533244633234343343443344434563444544434443553443533443443483374333343533634333332347342333423332323244323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass10 : vtest9 41983040 256 8192 prec10=true := by decide +kernel
private theorem cert10 : Covers 41983040 46177344 :=
  covers_eight 41983040 256 8192 prec10 (by decide) (by decide) pass10

private def prec11 : ℕ := 0x4334243344434543233332333335333442434543533323434324435444453343633443238353432333464464334443555453444456324443533333366343423332343243332444433522353443344334354334424444333443343343433444324824333454343435353552454334552343336424344544333332233345443443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass11 : vtest9 46177344 256 8192 prec11=true := by decide +kernel
private theorem cert11 : Covers 46177344 50371648 :=
  covers_eight 46177344 256 8192 prec11 (by decide) (by decide) pass11

private def prec12 : ℕ := 0x3344354243455334324353432532433344332333433325344433436333423533353434344526244334454333355333375374438344344333334454443343333453334434242642543355444443334434343423433553455364633674353333434354644323333342354343443345634434543342345335445363445346323433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass12 : vtest9 50371648 256 8192 prec12=true := by decide +kernel
private theorem cert12 : Covers 50371648 54565952 :=
  covers_eight 50371648 256 8192 prec12 (by decide) (by decide) pass12

private def prec13 : ℕ := 0x4342443254523244343343453444443443443458555343443324233345534544443433435344254433334445543437433533445232344353323343458334554444423333534353522245335333443454443333244343443435354323324542554334323563453532444353334333754343233644232233433423233543332533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass13 : vtest9 54565952 256 8192 prec13=true := by decide +kernel
private theorem cert13 : Covers 54565952 58760256 :=
  covers_eight 54565952 256 8192 prec13 (by decide) (by decide) pass13

private def prec14 : ℕ := 0x2353423434443533444332353433433342263343353333433255433435444345332444463443433343535233433433423333633643343353264433463635453436343354543445323453332335333335325433533334442532443433332542445434233445333634444436325244345335332444375253334333332443344233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass14 : vtest9 58760256 256 8192 prec14=true := by decide +kernel
private theorem cert14 : Covers 58760256 62954560 :=
  covers_eight 58760256 256 8192 prec14 (by decide) (by decide) pass14

private def prec15 : ℕ := 0x4433433343243243344434344243354364424333354353342355422313435434444542354243324433334635623353334366443254432343542243442333543344443344343354443338354544324333424335334344344433343553433444345432535333333334744333244335224244443365335443443333753353333244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass15 : vtest9 62954560 256 8192 prec15=true := by decide +kernel
private theorem cert15 : Covers 62954560 67148864 :=
  covers_eight 62954560 256 8192 prec15 (by decide) (by decide) pass15

private def prec16 : ℕ := 0x2443333544343535333336543443544244233443533433442434434433424423353345533436334222333334436543653433253233337443433363343334433444345533633334324225443445443334344323533244444333234374434333434534324555434533444334324347333435533433352343372424542455344543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass16 : vtest9 67148864 256 8192 prec16=true := by decide +kernel
private theorem cert16 : Covers 67148864 71343168 :=
  covers_eight 67148864 256 8192 prec16 (by decide) (by decide) pass16

private def prec17 : ℕ := 0x4453442333342636343333444254535444323524543344433344343334344443434422233243255443334353343454437543446433242343532335444443433343333331233434444334224353643344443323324335445335443663433325344536453345436462633483334343323334522326434535433433433542253444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass17 : vtest9 71343168 256 8192 prec17=true := by decide +kernel
private theorem cert17 : Covers 71343168 75537472 :=
  covers_eight 71343168 256 8192 prec17 (by decide) (by decide) pass17

private def prec18 : ℕ := 0x4253343354543435364334343344244235533333533432443444333433353374433444433334343344333336344454324673433554333334544253442434334733333433334334243334343322233523464533434433322743565337325322553434235243345325345334343342333644333345423354244424543333343443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass18 : vtest9 75537472 256 8192 prec18=true := by decide +kernel
private theorem cert18 : Covers 75537472 79731776 :=
  covers_eight 75537472 256 8192 prec18 (by decide) (by decide) pass18

private def prec19 : ℕ := 0x4333634453532643335334334563264344553522343444554433443323435364532345342833234323333243343343333233322244463344343334532334334444434333334244235335535434333433365442364442344343433333445334342432333553343342346445465232354546434334444444222325342433443424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass19 : vtest9 79731776 256 8192 prec19=true := by decide +kernel
private theorem cert19 : Covers 79731776 83926080 :=
  covers_eight 79731776 256 8192 prec19 (by decide) (by decide) pass19

private def prec20 : ℕ := 0x4423323542434434333324464563443344234323343433343347353523333422334634333433332343446745436342344324233633534542673355324543435434434354244353434335334373336454223246563333333434445533444343333355342445423345333424343544344442346524343543543534454234542554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass20 : vtest9 83926080 256 8192 prec20=true := by decide +kernel
private theorem cert20 : Covers 83926080 88120384 :=
  covers_eight 83926080 256 8192 prec20 (by decide) (by decide) pass20

private def prec21 : ℕ := 0x7455342453443533444362434634434222342453243333243434343344643654444335234344332533433446353333233343335253343234334434343443633342344343432244532233283343343433323353435444633643333654356452754326234353243543433433343333433334225327343444532654533433434343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass21 : vtest9 88120384 256 8192 prec21=true := by decide +kernel
private theorem cert21 : Covers 88120384 92314688 :=
  covers_eight 88120384 256 8192 prec21 (by decide) (by decide) pass21

private def prec22 : ℕ := 0x3465336244345434333444334443333333364437434644433333632334462356343342564444343644335352237543343344323464333433332234343333433224443545333333345533454432323433453434346333342345353232334453364423343544242443335454834323444334332432442324543442444434434323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22 : vtest9 92314688 256 8192 prec22=true := by decide +kernel
private theorem cert22 : Covers 92314688 96508992 :=
  covers_eight 92314688 256 8192 prec22 (by decide) (by decide) pass22

private def prec23 : ℕ := 0x4344432664355444343333433332334353432323334234334452424635363433433343363533433323233643335543233745342633574334334343433324343333242354234345534542434425343344324433243444546334334654343255354353444433242454445433334333525344543334354323233383325343343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23 : vtest9 96508992 256 8192 prec23=true := by decide +kernel
private theorem cert23 : Covers 96508992 100703296 :=
  covers_eight 96508992 256 8192 prec23 (by decide) (by decide) pass23

private def prec24 : ℕ := 0x5436353325333336423334453344743534424343334534334233546472433433644353335453243333434334544554443335434422242536453332544333443633345334444534434345344344434325363435234454435347423333353343337543233334454433445333334364323444423443562634334533443355334442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24 : vtest9 100703296 256 8192 prec24=true := by decide +kernel
private theorem cert24 : Covers 100703296 104897600 :=
  covers_eight 100703296 256 8192 prec24 (by decide) (by decide) pass24

private def prec25 : ℕ := 0x3345244334323333333445434244443335432353344334444425246343332333444335534243534333423333765543342343634332335333434333353344334453343543443345324233323425432463452443533424354345333443343335753343444343735443333353334332433534743356433533333323235433332353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25 : vtest9 104897600 256 8192 prec25=true := by decide +kernel
private theorem cert25 : Covers 104897600 109091904 :=
  covers_eight 104897600 256 8192 prec25 (by decide) (by decide) pass25

private def prec26 : ℕ := 0x3654344224334633334253443364353523343333353435333323544333333433454444336522343463332333334342344433324453343333523323433323423354334436443346436344222322632434844433434224422433333434333343343344443432433434343424436345433533454225334342439435434335473333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26 : vtest9 109091904 256 8192 prec26=true := by decide +kernel
private theorem cert26 : Covers 109091904 113286208 :=
  covers_eight 109091904 256 8192 prec26 (by decide) (by decide) pass26

private def prec27 : ℕ := 0x4343343642334444345455333435433344323333333444344355335354343335324435344553244433334333544444443334354446333244434333544453235365343176333434423444434323343354353464442435345454333263333444334423343323353345343344354432432343434436434432745456233333443352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27 : vtest9 113286208 256 8192 prec27=true := by decide +kernel
private theorem cert27 : Covers 113286208 117480512 :=
  covers_eight 113286208 256 8192 prec27 (by decide) (by decide) pass27

private def prec28 : ℕ := 0x3344453534323353233355247343347533444332464434442333422343334332333432323444245634435433426333435263556433543434453423322534435434243243353433334443474773552443323343336533443345234555244244433463536433334374444534323555463233253324533455634343564543345334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28 : vtest9 117480512 256 8192 prec28=true := by decide +kernel
private theorem cert28 : Covers 117480512 121674816 :=
  covers_eight 117480512 256 8192 prec28 (by decide) (by decide) pass28

private def prec29 : ℕ := 0x3334344344633235433433433233344332333354843335342544432433634433353442322533343344434354344533252433435333333355532222553353353333433454434443243535344343244354352442633634243333424333343324532453234433444343243434543244343235335433335354344333743352343353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29 : vtest9 121674816 256 8192 prec29=true := by decide +kernel
private theorem cert29 : Covers 121674816 125869120 :=
  covers_eight 121674816 256 8192 prec29 (by decide) (by decide) pass29

private def prec30 : ℕ := 0x2243453436363433334433332432352244453434335345443543424644334344333534543435367426333334432355345633343343644424334355253345443333332355336353333343344443343334553443425437443433435434333354432444433443444742323443243245533325433433343235343344443334543634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30 : vtest9 125869120 256 8192 prec30=true := by decide +kernel
private theorem cert30 : Covers 125869120 130063424 :=
  covers_eight 125869120 256 8192 prec30 (by decide) (by decide) pass30

private def prec31 : ℕ := 0x3252433333454334536424335344343643552334335344433433345335352333334343543333543443343344444243234354333323344332443323423334324625434334335743344255434354652324334763453353423553343354334533433433634423437443425334334333334354445434443433456323434444444333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31 : vtest9 130063424 256 8192 prec31=true := by decide +kernel
private theorem cert31 : Covers 130063424 134257728 :=
  covers_eight 130063424 256 8192 prec31 (by decide) (by decide) pass31

private def prec32 : ℕ := 0x5465343244434255435533433473334555434353343433334543375332354432234233625344544543455336433542434343523333243333443343544434632463333435342363434434296432443333323445334425555342333325344443654342324423454434353833233557333342444544436347324363433452434332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32 : vtest9 134257728 256 8192 prec32=true := by decide +kernel
private theorem cert32 : Covers 134257728 138452032 :=
  covers_eight 134257728 256 8192 prec32 (by decide) (by decide) pass32

private def prec33 : ℕ := 0x2544535333433334373542353544444354234544733453535335245444343343334433743333453333344836243235334434434445434344342434253244333643334423323542422433343332333434442425244334446444543226544333434532375433333233447445443335543433245354334534443426263544334454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33 : vtest9 138452032 256 8192 prec33=true := by decide +kernel
private theorem cert33 : Covers 138452032 142646336 :=
  covers_eight 138452032 256 8192 prec33 (by decide) (by decide) pass33

private def prec34 : ℕ := 0x4355332444343643333423654334335333444243342434423334444335234333243642334264357632343343544432335524455234337634334334335355245644334233642523335432542635434434524644454463344354334444453444324332535553434344443435333343327333333433333634234344227333433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34 : vtest9 142646336 256 8192 prec34=true := by decide +kernel
private theorem cert34 : Covers 142646336 146840640 :=
  covers_eight 142646336 256 8192 prec34 (by decide) (by decide) pass34

private def prec35 : ℕ := 0x5335343363445342333332335443444334333343343233532333543434322334443243234233432435336385253363353533424353333633345343454453353434334434343433733463254334235434533433733333533234344444422343335344334235355444345335556453347343544443334433384434333434434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35 : vtest9 146840640 256 8192 prec35=true := by decide +kernel
private theorem cert35 : Covers 146840640 151034944 :=
  covers_eight 146840640 256 8192 prec35 (by decide) (by decide) pass35

private def prec36 : ℕ := 0x4334342433353336432333343523853439235322434253434345463343433344333346532553464634342344344233733434434363536453453344334435343336236345452433554333543663434333433333563334344654533533323234623334334433343533345233644334332343335355444433434423433433333545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36 : vtest9 151034944 256 8192 prec36=true := by decide +kernel
private theorem cert36 : Covers 151034944 155229248 :=
  covers_eight 151034944 256 8192 prec36 (by decide) (by decide) pass36

private def prec37 : ℕ := 0x8324353334345432433335335349433334335435334333334433543244334444343523353447335353443443435743533444442335335362336374532524333433333334443323342434345445323432454423344438754256433233443343435434443353443343443344454333454333333463323343335442443453373344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37 : vtest9 155229248 256 8192 prec37=true := by decide +kernel
private theorem cert37 : Covers 155229248 159423552 :=
  covers_eight 155229248 256 8192 prec37 (by decide) (by decide) pass37

private def prec38 : ℕ := 0x7434343343335434233345333234334435422427334453433322343453433744234242333452434433337354454324334256454334337253433454433435323434245265433433324443433564335365434333333334645545545534434364454344333344433435233543344433452763367733444333335443326652244624
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38 : vtest9 159423552 256 8192 prec38=true := by decide +kernel
private theorem cert38 : Covers 159423552 163617856 :=
  covers_eight 159423552 256 8192 prec38 (by decide) (by decide) pass38

private def prec39 : ℕ := 0x2334333246345542433535352333334453544654743334424343334343323345425334233362354333332444532633334543333223223332454344442433353523253452333444442444353443442523434433352332423435233333338323243533323554335233532433336245232436533444245433433333853333444446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39 : vtest9 163617856 256 8192 prec39=true := by decide +kernel
private theorem cert39 : Covers 163617856 167812160 :=
  covers_eight 163617856 256 8192 prec39 (by decide) (by decide) pass39

private def prec40 : ℕ := 0x6433432423352437436544432354335423643333244355232533354643455333446352423534324335633353354354344734434544422433234334333334433433342433423354444333234734344334443435436354445423424543372244354334353322353324534445253573445235465444344344353432443643333455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40 : vtest9 167812160 256 8192 prec40=true := by decide +kernel
private theorem cert40 : Covers 167812160 172006464 :=
  covers_eight 167812160 256 8192 prec40 (by decide) (by decide) pass40

private def prec41 : ℕ := 0x5334433824743352433233444333343333532333343252344423244336237232354532343333323343434432323442325233544434434433533435323244343433744532333436433333453346443534334434435645333453325343344355544433433343654334333334434455443344644343435434344533334452243436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41 : vtest9 172006464 256 8192 prec41=true := by decide +kernel
private theorem cert41 : Covers 172006464 176200768 :=
  covers_eight 172006464 256 8192 prec41 (by decide) (by decide) pass41

private def prec42 : ℕ := 0x2433335335355435634423345625533433343333533333455433353434534342364233335333232363423533223362652456233244333332443354334333453434334454464333364243555365326454464454353354323443344654323633534333344543446363354343432434554454432332253443643434442544432333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42 : vtest9 176200768 256 8192 prec42=true := by decide +kernel
private theorem cert42 : Covers 176200768 180395072 :=
  covers_eight 176200768 256 8192 prec42 (by decide) (by decide) pass42

private def prec43 : ℕ := 0x5333345354554484244434435444334347423343222344346436433344423442333324444253334243434333343434544544444443436543745443444323433343345335354425336344244346346544343453544325344343334333334452432563533435343544223553335534446443343435424443244554332433433643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43 : vtest9 180395072 256 8192 prec43=true := by decide +kernel
private theorem cert43 : Covers 180395072 184589376 :=
  covers_eight 180395072 256 8192 prec43 (by decide) (by decide) pass43

private def prec44 : ℕ := 0x2343233434635433463354453333233343444362443244534435344535342343425543343422334323333534434433253327443335534654334233224342354434334629333433334432443443433234344233343234333532543333544535324443446356444533253535447333533343244433354553354352453333334643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44 : vtest9 184589376 256 8192 prec44=true := by decide +kernel
private theorem cert44 : Covers 184589376 188783680 :=
  covers_eight 184589376 256 8192 prec44 (by decide) (by decide) pass44

private def prec45 : ℕ := 0x3233344344455233524334743464343433334445335735342333522442333333456553432623363535533544344544353243335544453333273333345334534334542372335433433344542253253234332465534342455633333433244533355464465355232754464444344436623354334445323435653545524353343433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45 : vtest9 188783680 256 8192 prec45=true := by decide +kernel
private theorem cert45 : Covers 188783680 192977984 :=
  covers_eight 188783680 256 8192 prec45 (by decide) (by decide) pass45

private def prec46 : ℕ := 0x4333346645352433344374434444444347525323536334433322434443444334423524534454433443444433433423333432356435353453433333334443834345523343345253537634332344424335343332353532444423334343433334365253425533352433434434334434444423343256435635354233623535344643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46 : vtest9 192977984 256 8192 prec46=true := by decide +kernel
private theorem cert46 : Covers 192977984 197172288 :=
  covers_eight 192977984 256 8192 prec46 (by decide) (by decide) pass46

private def prec47 : ℕ := 0x4645255554363233333433343334442442343354344543333443433434463245433424334433443324333525334543446353524235335343234444433435333343232475443333353334434356435333324434333334434333423334235443633343353354334633346333326435352353244543333425324344452365533523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47 : vtest9 197172288 256 8192 prec47=true := by decide +kernel
private theorem cert47 : Covers 197172288 201366592 :=
  covers_eight 197172288 256 8192 prec47 (by decide) (by decide) pass47

private def prec48 : ℕ := 0x2434434374435233253243353434544344454334522243463334445334434544333333324333344444335333434334524343546344434274434433233422334343533422453324335333323442553533644542445435434425445743434354453344334333834343433343254443533434355443445654234346555453354433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48 : vtest9 201366592 256 8192 prec48=true := by decide +kernel
private theorem cert48 : Covers 201366592 205560896 :=
  covers_eight 201366592 256 8192 prec48 (by decide) (by decide) pass48

private def prec49 : ℕ := 0x5335443333644654343246464433534334234333443332442443333344334455333324434365335452325355442244446434442355443423233544234333334333434344443343345443334333364353342533343433422432344345356344344343434433353335345534323443343343524343433343333435733453343346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49 : vtest9 205560896 256 8192 prec49=true := by decide +kernel
private theorem cert49 : Covers 205560896 209755200 :=
  covers_eight 205560896 256 8192 prec49 (by decide) (by decide) pass49

private def prec50 : ℕ := 0x4243253323544333634346333323535433333334533333364344323343534335428644333247424574463435332232264323363434454532525253352443324354424334245434343423643334452345344334443243444334322545244233323434333543343423433443523333352433323325342432264463324335443475
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50 : vtest9 209755200 256 8192 prec50=true := by decide +kernel
private theorem cert50 : Covers 209755200 213949504 :=
  covers_eight 209755200 256 8192 prec50 (by decide) (by decide) pass50

private def prec51 : ℕ := 0x4234423333434563353433444333336355364536433444333234433344333333343332554424433543252433523644345345433463434453423742444433336442334334353333343333339343344443434432644558333444332634543553665434544334325432434455434343343554433249344333535463254354353324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51 : vtest9 213949504 256 8192 prec51=true := by decide +kernel
private theorem cert51 : Covers 213949504 218143808 :=
  covers_eight 213949504 256 8192 prec51 (by decide) (by decide) pass51

private def prec52 : ℕ := 0x33534534536435256432434355443343334333445333335a3442453334376263444343334432476434545455336444444434435426432453345345343354353443333353333344244535445464334564345333552452255333444433355434433532432457453353444443444325433335444353245234463435433433346353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52 : vtest9 218143808 256 8192 prec52=true := by decide +kernel
private theorem cert52 : Covers 218143808 222338112 :=
  covers_eight 218143808 256 8192 prec52 (by decide) (by decide) pass52

private def prec53 : ℕ := 0x2433364533333344433534444542343473333643434333633334334434333323426342336324532333553345434334433345344544433346333333232235333423844533332354364443533445332345335343443344244535543332333343534443543335324442343622336343355353333422325446533323422455453563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53 : vtest9 222338112 256 8192 prec53=true := by decide +kernel
private theorem cert53 : Covers 222338112 226532416 :=
  covers_eight 222338112 256 8192 prec53 (by decide) (by decide) pass53

private def prec54 : ℕ := 0x3243332354334453332344333334334334433448454334346334443445233533453323333434335432242473334434733335335533335334526343334353433332447833533554534333242464425733433443244363354343445533444434256334663552223434353433353463334433736533653433432324333444534234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54 : vtest9 226532416 256 8192 prec54=true := by decide +kernel
private theorem cert54 : Covers 226532416 230726720 :=
  covers_eight 226532416 256 8192 prec54 (by decide) (by decide) pass54

private def prec55 : ℕ := 0x3345552333323935446373454333343243344333343352443342533332345432248433233332533553333323445335433334344333223432333335432443334734433434333325345344335232433365423374533553327344443444433425525653233444432445524333444332433443345433544353343253344345333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55 : vtest9 230726720 256 8192 prec55=true := by decide +kernel
private theorem cert55 : Covers 230726720 234921024 :=
  covers_eight 230726720 256 8192 prec55 (by decide) (by decide) pass55

private def prec56 : ℕ := 0x4733234336345523355243633453323635339453332334343443344533333435233435333343444436553334333544333343275343243535424234233444333343346537234444332235454344442546536544443233343442353532333343543633342343534223235334733334426533333343355344333243344453434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56 : vtest9 234921024 256 8192 prec56=true := by decide +kernel
private theorem cert56 : Covers 234921024 239115328 :=
  covers_eight 234921024 256 8192 prec56 (by decide) (by decide) pass56

private def prec57 : ℕ := 0x3433333325363343734243545544333433434333534522533235335453333434233425534353334342334334324442332363555323544323655354245324634533333345232245435335333344344435343435345323333332333442353433354232533332443437335344333342353435543343433254333424425253534232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57 : vtest9 239115328 256 8192 prec57=true := by decide +kernel
private theorem cert57 : Covers 239115328 243309632 :=
  covers_eight 239115328 256 8192 prec57 (by decide) (by decide) pass57

private def prec58 : ℕ := 0x3523334353336343353433345223434434444533442344423633333343654344345343333446344333534346354533446355424243443424333434433235423364223543433464335343362343344534434542443334856335346433234543533544442843342433243334443442334454233343435435345452444456444353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58 : vtest9 243309632 256 8192 prec58=true := by decide +kernel
private theorem cert58 : Covers 243309632 247503936 :=
  covers_eight 243309632 256 8192 prec58 (by decide) (by decide) pass58

private def prec59 : ℕ := 0x2434333353545545822534444333435432344324423443434453243333334345444233545533342343443534442333333334364433425444323334433483542933324432533523335354334433363345445342232333333246434343332334453333363353343334344433543434223563446343544345554543334433234553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59 : vtest9 247503936 256 8192 prec59=true := by decide +kernel
private theorem cert59 : Covers 247503936 251698240 :=
  covers_eight 247503936 256 8192 prec59 (by decide) (by decide) pass59

private def prec60 : ℕ := 0x4736422454434344342343633233332334233543332443643545353533442435443634322343433424443354443443534344344534335242344445547544354332344442334343324433534232444233453333445334253334345333432343425433348334353225344353342653454322343433334422343433432434624322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60 : vtest9 251698240 256 8192 prec60=true := by decide +kernel
private theorem cert60 : Covers 251698240 255892544 :=
  covers_eight 251698240 256 8192 prec60 (by decide) (by decide) pass60

private def prec61 : ℕ := 0x4535264323332243445733443434333525525442243334444443332334333334524333334332333534332344533336433353343444443353244334443334533443333543433343344244333343544344536333543345363335543534243555444444235364334334353344364442333223333333424455344344444334234233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61 : vtest9 255892544 256 8192 prec61=true := by decide +kernel
private theorem cert61 : Covers 255892544 260086848 :=
  covers_eight 255892544 256 8192 prec61 (by decide) (by decide) pass61

private def prec62 : ℕ := 0x4325343462444233344633433433424554435423433444334343444432333433244343432353534434632534545223544235336454443344443333644423434433444353364342653543354355534344443324353535252443533645334574433323354244432523343324435332455334446334334335342564343443233344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62 : vtest9 260086848 256 8192 prec62=true := by decide +kernel
private theorem cert62 : Covers 260086848 264281152 :=
  covers_eight 260086848 256 8192 prec62 (by decide) (by decide) pass62

private def prec63 : ℕ := 0x5632333244445443433333443333433234254234433444244243343435344454334436333332334254243634343323443352333433433343335333234444523353333234533345264623435332353445444332243343443435343334333323353335343454332335454334353345335345544322443344334424234534333245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63 : vtest9 264281152 256 8192 prec63=true := by decide +kernel
private theorem cert63 : Covers 264281152 268475456 :=
  covers_eight 264281152 256 8192 prec63 (by decide) (by decide) pass63

private def prec64 : ℕ := 0x5433534243334234434354345445354332365344423333333334534254324542335355233334343434532444343433434533334433444333535444433946535244354523343435544353335443323435235335235445635454632233343333536223333423334334523433554534363344254534443444345353544334333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64 : vtest9 268475456 256 8192 prec64=true := by decide +kernel
private theorem cert64 : Covers 268475456 272669760 :=
  covers_eight 268475456 256 8192 prec64 (by decide) (by decide) pass64

private def prec65 : ℕ := 0x5385232335443734544453343344244443534344544443533423324355445344565354435465434433336534434434333444432434443452542243423243244444423353333277443433335345264535434332334432443544532224544345443433353344543344355325372543333334533634333233362247433343323474
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65 : vtest9 272669760 256 8192 prec65=true := by decide +kernel
private theorem cert65 : Covers 272669760 276864064 :=
  covers_eight 272669760 256 8192 prec65 (by decide) (by decide) pass65

private def prec66 : ℕ := 0x6343634434435532354743543543433434443234333333354333343433233353335353234243352424444233633333322233333533434334544543552234343344335543443352522543264342335233323354333323332233433334453236323443344444333224343425533523353772335335336534564436332434354345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66 : vtest9 276864064 256 8192 prec66=true := by decide +kernel
private theorem cert66 : Covers 276864064 281058368 :=
  covers_eight 276864064 256 8192 prec66 (by decide) (by decide) pass66

private def prec67 : ℕ := 0x3443335254433464234433233343453432233443334325336435357362423623344234433353423444344543433434245433353443487334223432363545443525234253333547424353353343342333543344723443433452435533545343544435434633333256333242334343443344343434336552534333543332434342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67 : vtest9 281058368 256 8192 prec67=true := by decide +kernel
private theorem cert67 : Covers 281058368 285252672 :=
  covers_eight 281058368 256 8192 prec67 (by decide) (by decide) pass67

private def prec68 : ℕ := 0x5654324443423625334333375634354353323333334233334444342433344434553433343853435443422335533342342323442452434234432343334333433334533445446534433b44434353334236322343444334234346544323236323434434445446434332244423335333344543543543344433734534254433633333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68 : vtest9 285252672 256 8192 prec68=true := by decide +kernel
private theorem cert68 : Covers 285252672 289446976 :=
  covers_eight 285252672 256 8192 prec68 (by decide) (by decide) pass68

private def prec69 : ℕ := 0x3463443323544434346434444364232243324344434538334333333543334334324334333335335435324243334253444434335435335343343536333434644433435333724343344333432332333334353243433364343443363374635344333345634233433243356523533343725443244424445324242427554335433633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69 : vtest9 289446976 256 8192 prec69=true := by decide +kernel
private theorem cert69 : Covers 289446976 293641280 :=
  covers_eight 289446976 256 8192 prec69 (by decide) (by decide) pass69

private def prec70 : ℕ := 0x534443343353343443433344335333333343534435235233b344334424334333443433423343332343234395324233444333343324533333433245443743344334344344333433334533323423343434442223452333433436322384433333543334242543433533634342375433443453333543433533333343443343534344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70 : vtest9 293641280 256 8192 prec70=true := by decide +kernel
private theorem cert70 : Covers 293641280 297835584 :=
  covers_eight 293641280 256 8192 prec70 (by decide) (by decide) pass70

private def prec71 : ℕ := 0x2553444534534423347743333354433434735344435433436323343426442445365333555424354326344335544436433253333754323343344233543444433524554243233345445432345558434433434544632322432423334345346442744434354464332552324334434352454364364434432323434535443535442734
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71 : vtest9 297835584 256 8192 prec71=true := by decide +kernel
private theorem cert71 : Covers 297835584 302029888 :=
  covers_eight 297835584 256 8192 prec71 (by decide) (by decide) pass71

private def prec72 : ℕ := 0x3334355243633435364344444343244546524345334335445335343334324336342323444433333346443323244333434244543444334337334332444333444344333346844633324344243442533323666452344433644434445335342243743334633334434344344545443543433333333253733353553633323373363343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72 : vtest9 302029888 256 8192 prec72=true := by decide +kernel
private theorem cert72 : Covers 302029888 306224192 :=
  covers_eight 302029888 256 8192 prec72 (by decide) (by decide) pass72

private def prec73 : ℕ := 0x4353352444322473345634342336344323433423533343532444432444335436234332535543453433456333233423445333233563334344446344466542343434342333643563443253436554333443423534333333343343442734333433333434244444343453423234454336324554534734435342643436363476444554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73 : vtest9 306224192 256 8192 prec73=true := by decide +kernel
private theorem cert73 : Covers 306224192 310418496 :=
  covers_eight 306224192 256 8192 prec73 (by decide) (by decide) pass73

private def prec74 : ℕ := 0x4354543343235445354353655343545655336554434343436344342344555352443435543443333333433337523333434433255443433434343323632443335353235323344332375355745322435343235463346354442274252563343355462343443435353342434375325345533573333443362563473443454343453355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74 : vtest9 310418496 256 8192 prec74=true := by decide +kernel
private theorem cert74 : Covers 310418496 314612800 :=
  covers_eight 310418496 256 8192 prec74 (by decide) (by decide) pass74

private def prec75 : ℕ := 0x2332424354323445345543444733342434452334334354352444332333343554423433453343223345324352653324333553655433545334333534344334253333355352543453463534343354445232435434442533524433334425533434334335443244534334435333342355434335435542323343943332333545452335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75 : vtest9 314612800 256 8192 prec75=true := by decide +kernel
private theorem cert75 : Covers 314612800 318807104 :=
  covers_eight 314612800 256 8192 prec75 (by decide) (by decide) pass75

private def prec76 : ℕ := 0x4354333323455458354534432463426323333532343432335344454555564354234344344336463425343443343343344842232334344334432533433244434333333333364353463232322326353534244344154433435334454433324233333432253352233343343443642353353333444633434433455333423334434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76 : vtest9 318807104 256 8192 prec76=true := by decide +kernel
private theorem cert76 : Covers 318807104 323001408 :=
  covers_eight 318807104 256 8192 prec76 (by decide) (by decide) pass76

private def prec77 : ℕ := 0x4644633733433232545423372343333433434333544334444253533653345434433364333544443443333443332232423344324453323333334444534334353443342356434354336353323543432343333243363322334443434335355322253443634435344533324423655343476334323253654324443643333447444532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77 : vtest9 323001408 256 8192 prec77=true := by decide +kernel
private theorem cert77 : Covers 323001408 327195712 :=
  covers_eight 323001408 256 8192 prec77 (by decide) (by decide) pass77

private def prec78 : ℕ := 0x3334423336334553324333343556333233343332343745233344353533454433462334324434243433443333333343233744354332233533334724232364344324244445344543535462334436245453353936346783236334343433643533344532632443465534343133437434353453434344353554333433444243433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78 : vtest9 327195712 256 8192 prec78=true := by decide +kernel
private theorem cert78 : Covers 327195712 331390016 :=
  covers_eight 327195712 256 8192 prec78 (by decide) (by decide) pass78

private def prec79 : ℕ := 0x5344235345335434334462333345333245344353353432337454332335634434233325344343334533434352657533442346424335373342445343555434334334243434432443433335542435245646344444454333433442342535334343323244337363332324438344453443244335544466343434444552343445346335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79 : vtest9 331390016 256 8192 prec79=true := by decide +kernel
private theorem cert79 : Covers 331390016 335584320 :=
  covers_eight 331390016 256 8192 prec79 (by decide) (by decide) pass79

private def prec80 : ℕ := 0x4433845333336343333424433443423422426466523534535525333454434442432242343334343233242634335235244324524543544333534442634544442363543433555275534353544443353244344445434343336536343342343433463222542444363333442432334242353434247324334433542535522443432274
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80 : vtest9 335584320 256 8192 prec80=true := by decide +kernel
private theorem cert80 : Covers 335584320 339778624 :=
  covers_eight 335584320 256 8192 prec80 (by decide) (by decide) pass80

private def prec81 : ℕ := 0x4533434435344434444343533425544532332434332423534642454653334943343436235442335325653426235442245424343332333333234445454324333434433423333434535434334444434563456234334444333434346434443425343433444533454356453454256333333334335444563a33442643444445433453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81 : vtest9 339778624 256 8192 prec81=true := by decide +kernel
private theorem cert81 : Covers 339778624 343972928 :=
  covers_eight 339778624 256 8192 prec81 (by decide) (by decide) pass81

private def prec82 : ℕ := 0x4343436432544436353544223543333233333453324333252474444634546434443333554223323342323333334433475534324353334433333553333473353334356434254343433345424333434533343533434444333334343653434543253333423422334433445624333423344434453433337434334345635424334423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82 : vtest9 343972928 256 8192 prec82=true := by decide +kernel
private theorem cert82 : Covers 343972928 348167232 :=
  covers_eight 343972928 256 8192 prec82 (by decide) (by decide) pass82

private def prec83 : ℕ := 0x5533446433353244335324334443443423444353233543545533442254223354553443343344854437345735324434623464353242462323423334443333432344334434343434333633343333334334343353433543445343244323763234344343533243243255334333533326344454383333434535334544333364534935
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83 : vtest9 348167232 256 8192 prec83=true := by decide +kernel
private theorem cert83 : Covers 348167232 352361536 :=
  covers_eight 348167232 256 8192 prec83 (by decide) (by decide) pass83

private def prec84 : ℕ := 0x4633323373454435442844352444454424344332233334434333534453563334333344334357342322343354343444333335335434443242553534343345238333433433324333363433344534345342353343245233334465235333443333434544344334434444343433444432442223442433353644443344344344753434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84 : vtest9 352361536 256 8192 prec84=true := by decide +kernel
private theorem cert84 : Covers 352361536 356555840 :=
  covers_eight 352361536 256 8192 prec84 (by decide) (by decide) pass84

private def prec85 : ℕ := 0x3343534343344433335635546544243446342544443634244233643444236536334222324324343273323343334637476335443442437335344463434333444344333352335429442633624332334244334225424543233323354544544444433334634325445252452344433254334342544533233333344324423545443533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85 : vtest9 356555840 256 8192 prec85=true := by decide +kernel
private theorem cert85 : Covers 356555840 360750144 :=
  covers_eight 356555840 256 8192 prec85 (by decide) (by decide) pass85

private def prec86 : ℕ := 0x2433434442543565343533423633433443343642443444333352344333336235443464432343325522344443523346435333235544453533523434362844623633445345433344343343463334453447325534635333332644355442343543263544344332536534333263433732353453344354576343634334545333333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86 : vtest9 360750144 256 8192 prec86=true := by decide +kernel
private theorem cert86 : Covers 360750144 364944448 :=
  covers_eight 360750144 256 8192 prec86 (by decide) (by decide) pass86

private def prec87 : ℕ := 0x4653344563753324447442343344333453533342355435444434253544544454343545435345453355334544443333432333454434444237435344543445333542345353463532444354233443343434345346344434343433334522335545344324332343235333444323243354334423543237334335544324543464443444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87 : vtest9 364944448 256 8192 prec87=true := by decide +kernel
private theorem cert87 : Covers 364944448 369138752 :=
  covers_eight 364944448 256 8192 prec87 (by decide) (by decide) pass87

private def prec88 : ℕ := 0x3322234366234544634335434333323456332335532363343424443553335524344444325333343443353343353443534432452333434326342245434343634242426345333543744242324445353433454434433443534544344343334325532433343533333532643442443434234433443324436733424344444434433233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88 : vtest9 369138752 256 8192 prec88=true := by decide +kernel
private theorem cert88 : Covers 369138752 373333056 :=
  covers_eight 369138752 256 8192 prec88 (by decide) (by decide) pass88

private def prec89 : ℕ := 0x2623454532423434246443642423444354354434343345353336453662352333944633345436446325363234363233332353564443344235363424353333535244454443543334333443244332324333433644533423544443333442443433373334323343556433653365344233734344534333343432334333462346434463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89 : vtest9 373333056 256 8192 prec89=true := by decide +kernel
private theorem cert89 : Covers 373333056 377527360 :=
  covers_eight 373333056 256 8192 prec89 (by decide) (by decide) pass89

private def prec90 : ℕ := 0x3764433454443353344532346346344345332433522264354434323433325363435437333343352355343433423345433334324445332333334353333333333334373233343335423445334452344343544353332253443333434333533634833353433543425463464335433355444343445353345334334334234623234334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90 : vtest9 377527360 256 8192 prec90=true := by decide +kernel
private theorem cert90 : Covers 377527360 381721664 :=
  covers_eight 377527360 256 8192 prec90 (by decide) (by decide) pass90

private def prec91 : ℕ := 0x3442434233553543374334334243453332253334243443422423354433453432433543436563433253343443324242252253233553323333532444333423333543334532334343453343343433333454323262343443544323342343454544534334544343333434334834435633334644444645342353326343334332333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91 : vtest9 381721664 256 8192 prec91=true := by decide +kernel
private theorem cert91 : Covers 381721664 385915968 :=
  covers_eight 381721664 256 8192 prec91 (by decide) (by decide) pass91

private def prec92 : ℕ := 0x3435254553543533435434432543324334433444445453363342545333644234333233444453443444473422335732354433435444345343343333543543444344553532644434353553542456434545433534345342333735344434433443346642645334443344434334343342433433444342334454342444343734533243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92 : vtest9 385915968 256 8192 prec92=true := by decide +kernel
private theorem cert92 : Covers 385915968 390110272 :=
  covers_eight 385915968 256 8192 prec92 (by decide) (by decide) pass92

private def prec93 : ℕ := 0x4753432247354553342336354534423443323334323343255426524553544353334444263342333333443433433325332352323434533344643753233234333573624435643332624525343424454532432434434733535345444333444353443434333333634533644334424555224334435332443435363325234335335344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93 : vtest9 390110272 256 8192 prec93=true := by decide +kernel
private theorem cert93 : Covers 390110272 394304576 :=
  covers_eight 390110272 256 8192 prec93 (by decide) (by decide) pass93

private def prec94 : ℕ := 0x5623423323442523436433433344253322434434644353344334533244352644544343442225244342436534243424384333423334434374334444343345334434456444444644824543443434564433354338333334445335332333334353533353444333646453262532355332343346233334365544444353443734633433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94 : vtest9 394304576 256 8192 prec94=true := by decide +kernel
private theorem cert94 : Covers 394304576 398498880 :=
  covers_eight 394304576 256 8192 prec94 (by decide) (by decide) pass94

private def prec95 : ℕ := 0x3453335425633333444425344433563645545544232444444325324286543545343325334243342352453333733424354346343633753442252453533234454444523233433324434344333426444335343343545454434333455335332445334333763344533444423273433532227356434423444243333349543433433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95 : vtest9 398498880 256 8192 prec95=true := by decide +kernel
private theorem cert95 : Covers 398498880 402693184 :=
  covers_eight 398498880 256 8192 prec95 (by decide) (by decide) pass95

private def prec96 : ℕ := 0x335534345354222343743434243444434234443455434333253333323343442532324343536333755333443654557553733256344244333524344543533434456443553224343343354644335443433343433334333424a425333433242423436334353333342365332623443335434326445343343244453432422333643343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96 : vtest9 402693184 256 8192 prec96=true := by decide +kernel
private theorem cert96 : Covers 402693184 406887488 :=
  covers_eight 402693184 256 8192 prec96 (by decide) (by decide) pass96

private def prec97 : ℕ := 0x2254343433483443544432363523324434353434363533453453344353333233535334343534462333343633333635243434464323644323444323433245343522343523442433343433533553334354653444243535274336643444333333243434334533342553244453245343352434333435243434344233334334433453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97 : vtest9 406887488 256 8192 prec97=true := by decide +kernel
private theorem cert97 : Covers 406887488 411081792 :=
  covers_eight 406887488 256 8192 prec97 (by decide) (by decide) pass97

private def prec98 : ℕ := 0x4343234333443354334334343334654346223444535425333443433534434535353345455433544346353334444446433243465346363433533324332253223443433344337336534334332244334323433346434444543744323533532333652343344443434334443746533327334435447433543343343332434324336246
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98 : vtest9 411081792 256 8192 prec98=true := by decide +kernel
private theorem cert98 : Covers 411081792 415276096 :=
  covers_eight 411081792 256 8192 prec98 (by decide) (by decide) pass98

private def prec99 : ℕ := 0x3333355235444333443232445446233332433434553433473334325343433234464333324343433426333334434343434333342344523234483234334334334323343333453236443433352334334553345433332453344543333354234253324434233345222424624363742243444354323333443435544335476434533533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99 : vtest9 415276096 256 8192 prec99=true := by decide +kernel
private theorem cert99 : Covers 415276096 419470400 :=
  covers_eight 415276096 256 8192 prec99 (by decide) (by decide) pass99

private def prec100 : ℕ := 0x3244342333536334333465353454323443543434453524564433543353346344334475433534333342333433424534363554353345435334543353334334333354433354454434363343345544222652343333444435343332342443325323334343533354423328344334543434543453443234224242443434443448534434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100 : vtest9 419470400 256 8192 prec100=true := by decide +kernel
private theorem cert100 : Covers 419470400 423664704 :=
  covers_eight 419470400 256 8192 prec100 (by decide) (by decide) pass100

private def prec101 : ℕ := 0x5464343433433333433243334545243334273343343324325353733434433453344355323356454353733324535444433344352735353343334253344332434253233325337434332242422564424543533232443453242254543433534344323442333343254443332343335244343332434543443552443343434333434334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101 : vtest9 423664704 256 8192 prec101=true := by decide +kernel
private theorem cert101 : Covers 423664704 427859008 :=
  covers_eight 423664704 256 8192 prec101 (by decide) (by decide) pass101

private def prec102 : ℕ := 0x3633344533434323443445443345334352633334334335334334343344223343333434344343353433432433344544535334563256433353335543443343353444554233454343532463434424383234485335633334435225354353442443235345422633543335433233343464453343434433743443447524523433348345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102 : vtest9 427859008 256 8192 prec102=true := by decide +kernel
private theorem cert102 : Covers 427859008 432053312 :=
  covers_eight 427859008 256 8192 prec102 (by decide) (by decide) pass102

private def prec103 : ℕ := 0x2434734253232324343434243433343434554432324334435443346343433432323434334533333533334535643443432444353326234635333432434344353432343246443445435352354443442433543244444342453243446443264243544233565342335432443324443443332385334244455433533443553444435633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103 : vtest9 432053312 256 8192 prec103=true := by decide +kernel
private theorem cert103 : Covers 432053312 436247616 :=
  covers_eight 432053312 256 8192 prec103 (by decide) (by decide) pass103

private def prec104 : ℕ := 0x6322444543532333443345333522273343345334633445723335443622444442334343453536444534525343433425323354464343463473734453346332333343353944442433443333423356433544332343343344423333433428232533753445344332344533253543433344534343433542445443333652233344344434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104 : vtest9 436247616 256 8192 prec104=true := by decide +kernel
private theorem cert104 : Covers 436247616 440441920 :=
  covers_eight 436247616 256 8192 prec104 (by decide) (by decide) pass104

private def prec105 : ℕ := 0x3543223543344552753443534443644436343373554533433334532444334433542433363342333443442443346334332453333324335344353533342523444345344363344444553433334343423253433443423333446444365534344353443332453332643433334335454434533636254445333445454425335333634343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105 : vtest9 440441920 256 8192 prec105=true := by decide +kernel
private theorem cert105 : Covers 440441920 444636224 :=
  covers_eight 440441920 256 8192 prec105 (by decide) (by decide) pass105

private def prec106 : ℕ := 0x4234654333434354734435232444444264433333433324343442334335334426253533443443342443236232444535535533344644233333453435655724343454436345333444445433332434334332335243444345553443434246333434333343463833533353333355446434243432334334534433333522234333924382
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106 : vtest9 444636224 256 8192 prec106=true := by decide +kernel
private theorem cert106 : Covers 444636224 448830528 :=
  covers_eight 444636224 256 8192 prec106 (by decide) (by decide) pass106

private def prec107 : ℕ := 0x2534334535633323335435245243343743544253334334433255223534473633323245364433342644323455322332644343346243343433533354433535435543543444343333343233245343534344335333334444345444543463334563443534563233335444444533533343644354443333434344233363453535332322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107 : vtest9 448830528 256 8192 prec107=true := by decide +kernel
private theorem cert107 : Covers 448830528 453024832 :=
  covers_eight 448830528 256 8192 prec107 (by decide) (by decide) pass107

private def prec108 : ℕ := 0x3444254754334444445232545533444344442343444343233333233332335444434443243233233334443339443343535544333335364344433646342334354324332355432532333524532543243443333344443333244434345343353534333743355344423323433373324344434355332432483335483244344543344373
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108 : vtest9 453024832 256 8192 prec108=true := by decide +kernel
private theorem cert108 : Covers 453024832 457219136 :=
  covers_eight 453024832 256 8192 prec108 (by decide) (by decide) pass108

private def prec109 : ℕ := 0x4333335253433353344232653333433334443333444443532343432445443343443553343554322423333442445522433343343443443534434438344643444332443333244332464843444433333342334323445534342244334445344339343233324545423454343323434453333333435352653345345424543555344265
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109 : vtest9 457219136 256 8192 prec109=true := by decide +kernel
private theorem cert109 : Covers 457219136 461413440 :=
  covers_eight 457219136 256 8192 prec109 (by decide) (by decide) pass109

private def prec110 : ℕ := 0x3354323433343546243337333445343443244436345245333655333425435343634632333353344454346343533646444343543445436343446333543331333342223323233434342324633554336343334235344655533542333334355345533745333345464354364223523343422753434345234325433433323374344423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110 : vtest9 461413440 256 8192 prec110=true := by decide +kernel
private theorem cert110 : Covers 461413440 465607744 :=
  covers_eight 461413440 256 8192 prec110 (by decide) (by decide) pass110

private def prec111 : ℕ := 0x2444353454343335333334433444534542533362434643433322334354354443354434245233342455423344333464344554323322352333323353223333344565333334333324733454443333345443354343453443324345333333544443354442444343433332444233452426653274464454443343436343232325424442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111 : vtest9 465607744 256 8192 prec111=true := by decide +kernel
private theorem cert111 : Covers 465607744 469802048 :=
  covers_eight 465607744 256 8192 prec111 (by decide) (by decide) pass111

private def prec112 : ℕ := 0x5544363333334333432435633254463353442343433435453433373346344334533373354544533444637344333344443655454343343443443352223533343554444334355344355243433343335653332433433244434344233354244323335453234354373434336445623233335332523543553558356432344355343644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112 : vtest9 469802048 256 8192 prec112=true := by decide +kernel
private theorem cert112 : Covers 469802048 473996352 :=
  covers_eight 469802048 256 8192 prec112 (by decide) (by decide) pass112

private def prec113 : ℕ := 0x3242344563433423372453334245444544434323522335234454332232444433343235355344533442343332484336433424443445344433333433534445333544263243643335344343344244537333346344322334323434334543623425434533345233423244434233443745342433443735434243535323333332333354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113 : vtest9 473996352 256 8192 prec113=true := by decide +kernel
private theorem cert113 : Covers 473996352 478190656 :=
  covers_eight 473996352 256 8192 prec113 (by decide) (by decide) pass113

private def prec114 : ℕ := 0x3347444343332355333425533343524243343343434325335334254354344333333335333435444232424253443734424444337444334433334335562335544223333384554533334334422245334333433542353345334233924263433432335443443343523333443524653344335525233345434643333355443233644334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114 : vtest9 478190656 256 8192 prec114=true := by decide +kernel
private theorem cert114 : Covers 478190656 482384960 :=
  covers_eight 478190656 256 8192 prec114 (by decide) (by decide) pass114

private def prec115 : ℕ := 0x2443326553634337334363433423736544336423333345244434333344653754343252452443323425544326333334374452343234565333354445533446534553335634353326442343553544343433245334533223453444335336334343233343323344364343333353453333534343242372533563235453533433444354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115 : vtest9 482384960 256 8192 prec115=true := by decide +kernel
private theorem cert115 : Covers 482384960 486579264 :=
  covers_eight 482384960 256 8192 prec115 (by decide) (by decide) pass115

private def prec116 : ℕ := 0x3332342343534342343453344544455433543437343443432354344433234442434343453434336743533752333344433423434453336354253342344432434254453344333234733435533535535344333733643536342443343243643732334243244243433443443563533353433354335574433244333334442334434443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116 : vtest9 486579264 256 8192 prec116=true := by decide +kernel
private theorem cert116 : Covers 486579264 490773568 :=
  covers_eight 486579264 256 8192 prec116 (by decide) (by decide) pass116

private def prec117 : ℕ := 0x3443665343244435443443544444333433343433463323355432334333523233434353543542523434343333334433433433443433646323432235333342333443543434344445344323453443333445322333454335455232334444435344254335333336332333362653454333533334343345353432355534443453423433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117 : vtest9 490773568 256 8192 prec117=true := by decide +kernel
private theorem cert117 : Covers 490773568 494967872 :=
  covers_eight 490773568 256 8192 prec117 (by decide) (by decide) pass117

private def prec118 : ℕ := 0x3332634242345533232233433434335333433323352444443632344535554334243444432334335543334234432344254524542424552343234434435353543414543335345733553434334334342333544443634523323656543433443334424433544344553346423353232463454353242333353733254736354233325235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118 : vtest9 494967872 256 8192 prec118=true := by decide +kernel
private theorem cert118 : Covers 494967872 499162176 :=
  covers_eight 494967872 256 8192 prec118 (by decide) (by decide) pass118

private def prec119 : ℕ := 0x4334423454522536343433533334344232343623433253343635434533335345423334453423343333363344334454333563342334344565535343733342336333334335234443335444323542335434326433425344444543344244363342445244455346233444436233433353345343424235352435443455336464324455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119 : vtest9 499162176 256 8192 prec119=true := by decide +kernel
private theorem cert119 : Covers 499162176 503356480 :=
  covers_eight 499162176 256 8192 prec119 (by decide) (by decide) pass119

private def prec120 : ℕ := 0x4343432443453353343335333534364234333432443334243433345653442343565453333345433334332335443426534456434443326343443543343533524342333354363442537345343323234333233333453254435344227437233343243533544336353343533533333435433345323335333433343343333334365432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120 : vtest9 503356480 256 8192 prec120=true := by decide +kernel
private theorem cert120 : Covers 503356480 507550784 :=
  covers_eight 503356480 256 8192 prec120 (by decide) (by decide) pass120

private def prec121 : ℕ := 0x6454633344333334353336642464233344333434332433343332333333353343453344462324433324332232484523333434334435343334443333344333334424333534633344233334433245554524423344454353353324533333444233344433434423433334335432233434434264552424333342253332233364443332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121 : vtest9 507550784 256 8192 prec121=true := by decide +kernel
private theorem cert121 : Covers 507550784 511745088 :=
  covers_eight 507550784 256 8192 prec121 (by decide) (by decide) pass121

private def prec122 : ℕ := 0x4424334434343252333753463342654333337423343452523454443434443343324243443472133343534353433242232535234444443523733344444344334346563323434334333234434334743363343573353252426444443366253224334434353343544327333443652423233244233334534435423434323424335434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122 : vtest9 511745088 256 8192 prec122=true := by decide +kernel
private theorem cert122 : Covers 511745088 515939392 :=
  covers_eight 511745088 256 8192 prec122 (by decide) (by decide) pass122

private def prec123 : ℕ := 0x4432343245334242243434232654433243343322332444344233344444353342472344634434423436442343445454224333544465535523333432444234435343634323244333343334532443334332633533443335444343374343473344354343334334334352243333354425233332333445337434553343333435444343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123 : vtest9 515939392 256 8192 prec123=true := by decide +kernel
private theorem cert123 : Covers 515939392 520133696 :=
  covers_eight 515939392 256 8192 prec123 (by decide) (by decide) pass123

private def prec124 : ℕ := 0x3433624265326333433243253424443244544334343444543234233433332364653433542353243343534354323335343623464344344443445343444434463435333245233355534445324243243534324554336335453344353526535343445434543444233353322434355373343535256333533355333334333422433234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124 : vtest9 520133696 256 8192 prec124=true := by decide +kernel
private theorem cert124 : Covers 520133696 524328000 :=
  covers_eight 520133696 256 8192 prec124 (by decide) (by decide) pass124

private def prec125 : ℕ := 0x4433435334825534636353453263442343342433334453353433242533334333524333344334444332365353334344743452354346353334632343435464333346432336344544234544343243354443952456344633353344443334346434444354636645443425323433344434343333445353434265433243234434433442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125 : vtest9 524328000 256 8192 prec125=true := by decide +kernel
private theorem cert125 : Covers 524328000 528522304 :=
  covers_eight 524328000 256 8192 prec125 (by decide) (by decide) pass125

private def prec126 : ℕ := 0x3473323423333343443434352533546333334743643542353483334326443544333333333333433334463343433325423344543234443334443435435443333343233343464444325344762543333333325353342425553325334455334353444344742335437452343335343455332244423333643424333544343334556233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126 : vtest9 528522304 256 8192 prec126=true := by decide +kernel
private theorem cert126 : Covers 528522304 532716608 :=
  covers_eight 528522304 256 8192 prec126 (by decide) (by decide) pass126

private def prec127 : ℕ := 0x4433333623376253335245345343333535434325333326343533344466542554345334335343436363345433333534342436233434234444324424453452333345335435544443433234434343438333434354533433333342434443633343435453347365463436454534534337536336436235443554435443333245332354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127 : vtest9 532716608 256 8192 prec127=true := by decide +kernel
private theorem cert127 : Covers 532716608 536910912 :=
  covers_eight 532716608 256 8192 prec127 (by decide) (by decide) pass127

private def prec128 : ℕ := 0x3345433345343443553343336324334343433334636444343333544533343343434353332333434534346453334533333332555335432555343334645243333454533534443444335334364233545344323344642234445233333333674633334454234264254352432562623423536433644343434534432445433344533244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128 : vtest9 536910912 256 8192 prec128=true := by decide +kernel
private theorem cert128 : Covers 536910912 541105216 :=
  covers_eight 536910912 256 8192 prec128 (by decide) (by decide) pass128

private def prec129 : ℕ := 0x3243233432243433473436342454444332354343524535444333355434524334622423443332343334424333354443333344233454342442345264335532434545563943642333333333324343453244543444443344433334334334453234564236333353434634452333343434436323353633344436353433434343345233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129 : vtest9 541105216 256 8192 prec129=true := by decide +kernel
private theorem cert129 : Covers 541105216 545299520 :=
  covers_eight 541105216 256 8192 prec129 (by decide) (by decide) pass129

private def prec130 : ℕ := 0x2366434535233333653532573523332332353443334634345443443442363322566443342454353455324333442235334444234352434433452443442354443244344345345332332443343434333343334443345243323333444446332434463532334525343423424643443334333374263333424443343335354447355562
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130 : vtest9 545299520 256 8192 prec130=true := by decide +kernel
private theorem cert130 : Covers 545299520 549493824 :=
  covers_eight 545299520 256 8192 prec130 (by decide) (by decide) pass130

private def prec131 : ℕ := 0x3355325543543333432334233334334553553333335332643434432343354333333252443443234436433443334463434434334534334333454534433344333532424323443624455434632433344524444334333343534323433436333333443563333432324474344574444335453345433353323533354543334223427545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131 : vtest9 549493824 256 8192 prec131=true := by decide +kernel
private theorem cert131 : Covers 549493824 553688128 :=
  covers_eight 549493824 256 8192 prec131 (by decide) (by decide) pass131

private def prec132 : ℕ := 0x3433333432443334433333353334334344333433337644437334234424445334354333363354554323343335333243333334542374332332345852434337375533354343343354443332333433344633243224273333643344336253333434235444353334543443432452343353545323252434344343443433443543264442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132 : vtest9 553688128 256 8192 prec132=true := by decide +kernel
private theorem cert132 : Covers 553688128 557882432 :=
  covers_eight 553688128 256 8192 prec132 (by decide) (by decide) pass132

private def prec133 : ℕ := 0x4443333244453334534342253354764344352456645342354334335243436443363343234442443323232552375553323234353444545343823334563335352443443435844243222344454444335335233353534444434233235543664344645353334223457335423532434335342344334334333334653353234333344344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133 : vtest9 557882432 256 8192 prec133=true := by decide +kernel
private theorem cert133 : Covers 557882432 562076736 :=
  covers_eight 557882432 256 8192 prec133 (by decide) (by decide) pass133

private def prec134 : ℕ := 0x8443334453354454355433543443554333323453444264354223353234242434325443323344535834344343364343235353343332345454334332444334338445353343333434443344322323333233223455464333347445344422544436343234243445534344453738553443233535444454345552733333453355634423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134 : vtest9 562076736 256 8192 prec134=true := by decide +kernel
private theorem cert134 : Covers 562076736 566271040 :=
  covers_eight 562076736 256 8192 prec134 (by decide) (by decide) pass134

private def prec135 : ℕ := 0x6643333453434324333333334346333445464323322333453323423453333342332524332433343223343433223337456456453334233543333233354452443434455432542336322523434332434233444734334333364334343334484446433333434354326443343233424534734343322334333443364333254433423534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135 : vtest9 566271040 256 8192 prec135=true := by decide +kernel
private theorem cert135 : Covers 566271040 570465344 :=
  covers_eight 566271040 256 8192 prec135 (by decide) (by decide) pass135

private def prec136 : ℕ := 0x3644444336433354232534632335362342444333325444335354444343433436345332345353332377543344424334433343363333343444433363443334333523335345623434442453342444243233334242233435645332336352244534343444335432325533334446443235445243732344544344344322354432446742
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136 : vtest9 570465344 256 8192 prec136=true := by decide +kernel
private theorem cert136 : Covers 570465344 574659648 :=
  covers_eight 570465344 256 8192 prec136 (by decide) (by decide) pass136

private def prec137 : ℕ := 0x4433354533333434435446333434343333443445346522444355643424453343455435454363345352345424345443436344432243442447423433442336334433433333443543434324455343443433333345333333457344423543533444334345334533333532334533344234443323425335355334434354432453344335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137 : vtest9 574659648 256 8192 prec137=true := by decide +kernel
private theorem cert137 : Covers 574659648 578853952 :=
  covers_eight 574659648 256 8192 prec137 (by decide) (by decide) pass137

private def prec138 : ℕ := 0x5444445443443363335463334433323324433344333243454366443433444453633243423343335545443434453264452336334634333343423553346333323342425444333343453243843323333264353376323243334334352632232333333233334623332334353243345233335237533433443343335443425345555533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138 : vtest9 578853952 256 8192 prec138=true := by decide +kernel
private theorem cert138 : Covers 578853952 583048256 :=
  covers_eight 578853952 256 8192 prec138 (by decide) (by decide) pass138

private def prec139 : ℕ := 0x223333244332343343434432443434333242343232444333643334334344335344444232553243343344433364443544433454545445334463545444442323343543342335435333435343346235433243534423543433454543463433442243444534344436333343335435244434452654524364422433443433354523344b
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139 : vtest9 583048256 256 8192 prec139=true := by decide +kernel
private theorem cert139 : Covers 583048256 587242560 :=
  covers_eight 583048256 256 8192 prec139 (by decide) (by decide) pass139

private def prec140 : ℕ := 0x4243343524343346642335423245433724523232333345444344444445353344343455434433344424333333333443532333434343433435434353463465342535424233235352437333332244336243433634345334323433333333344333444363446454332435446534244444433424463343424443225434343435433233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140 : vtest9 587242560 256 8192 prec140=true := by decide +kernel
private theorem cert140 : Covers 587242560 591436864 :=
  covers_eight 587242560 256 8192 prec140 (by decide) (by decide) pass140

private def prec141 : ℕ := 0x4454234433534433445532322442634353473342553325434332424235334345423333435353443453553332442333533432435333333443343455444453333232433353434534454232543335634653345336443324365324334334463433533233543533645432432232434342333235433644344444535344654345343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141 : vtest9 591436864 256 8192 prec141=true := by decide +kernel
private theorem cert141 : Covers 591436864 595631168 :=
  covers_eight 591436864 256 8192 prec141 (by decide) (by decide) pass141

private def prec142 : ℕ := 0x4343254343444332443423443353424333523444333524233444434565324343443444333453454432343424434354533353433353333334352344353347533234433333343423235454434434255233433343532343333332354324342452246556732442344334433643424674353432432335354333546773444524345623
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142 : vtest9 595631168 256 8192 prec142=true := by decide +kernel
private theorem cert142 : Covers 595631168 599825472 :=
  covers_eight 595631168 256 8192 prec142 (by decide) (by decide) pass142

private def prec143 : ℕ := 0x4554343433434454333433445444453343334232544434352333223333332334533356445454333333474642353446233344333223373233444433543333434444343433445854356346333533343533324444535333334346225333422233342344475333433433336232343423447354344344444453232232642453423443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143 : vtest9 599825472 256 8192 prec143=true := by decide +kernel
private theorem cert143 : Covers 599825472 604019776 :=
  covers_eight 599825472 256 8192 prec143 (by decide) (by decide) pass143

private def prec144 : ℕ := 0x4353443455443424433445634573333533445433334373335423533433334335344453333453345342445444743452532344343533233432254344343334433344344343533245532354453344335233454343642342344433433235436433344434324333423335334344354334233533445343343345752442353354334335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144 : vtest9 604019776 256 8192 prec144=true := by decide +kernel
private theorem cert144 : Covers 604019776 608214080 :=
  covers_eight 604019776 256 8192 prec144 (by decide) (by decide) pass144

private def prec145 : ℕ := 0x3534443434434437543434445433334452324334433443333433644333533353443343325464423333433332323534433543544443534543463443345934574353334634334443433453344434335444435324343333433343353555444535234333343343523433435534334333433234333223434442443343354344423445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145 : vtest9 608214080 256 8192 prec145=true := by decide +kernel
private theorem cert145 : Covers 608214080 612408384 :=
  covers_eight 608214080 256 8192 prec145 (by decide) (by decide) pass145

private def prec146 : ℕ := 0x4344433444433534453434543343333743324234334344355324334334336543243353333344333343363433324343454324353423342433343344255334535353342433463444422533435344635344353333433543444433363334353434343337334532345535557353363433435234524463443433563333374444243245
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146 : vtest9 612408384 256 8192 prec146=true := by decide +kernel
private theorem cert146 : Covers 612408384 616602688 :=
  covers_eight 612408384 256 8192 prec146 (by decide) (by decide) pass146

private def prec147 : ℕ := 0x3334433444454444554536244625445233443325333553424434324544433445332364333355444342243623543442363534343224353543563245335335533424343523432232345434462434324733334346276444353444432543433644434435334443334333433443643344333434643333a44453254453223242344436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147 : vtest9 616602688 256 8192 prec147=true := by decide +kernel
private theorem cert147 : Covers 616602688 620796992 :=
  covers_eight 616602688 256 8192 prec147 (by decide) (by decide) pass147

private def prec148 : ℕ := 0x7343553445353264334442445334444543643453433333334333343534354433349454253433445343233344253324334534343624423553635336333354463334435432334335234233332334336433425333333334333343344333435443443354453654453342554443343423343443344332234233323444332333432533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148 : vtest9 620796992 256 8192 prec148=true := by decide +kernel
private theorem cert148 : Covers 620796992 624991296 :=
  covers_eight 620796992 256 8192 prec148 (by decide) (by decide) pass148

private def prec149 : ℕ := 0x3343534334442353432432335462433463334355354333544333334423333343455464333623235343323253634446344332333324644445254363623423633346323343433353332433244353347733542357452335423343342253474349675524334333444335343343354434232333443323454445353232332232523335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149 : vtest9 624991296 256 8192 prec149=true := by decide +kernel
private theorem cert149 : Covers 624991296 629185600 :=
  covers_eight 624991296 256 8192 prec149 (by decide) (by decide) pass149

private def prec150 : ℕ := 0x5323346454535323334464335343434432633335333444344455544334353654455332435333463534526546643435432242425634443433434346434584643434244454343243344323433544252436445434434343444336323333534333333436437356432463232234465852644535244353546343333434444453443343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150 : vtest9 629185600 256 8192 prec150=true := by decide +kernel
private theorem cert150 : Covers 629185600 633379904 :=
  covers_eight 629185600 256 8192 prec150 (by decide) (by decide) pass150

private def prec151 : ℕ := 0x3233843343434334423363335434433233345534432573532424333434535432335344433434432434453334342333432353824434435543234334334343333353323233343643543425333433252333543235333336423655362434333532334375344333452234544563344463534435476345345344434244323323423443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151 : vtest9 633379904 256 8192 prec151=true := by decide +kernel
private theorem cert151 : Covers 633379904 637574208 :=
  covers_eight 633379904 256 8192 prec151 (by decide) (by decide) pass151

private def prec152 : ℕ := 0x5345325444437444543636442332544343542343353343433355354432433334343532236344444335333525434544334345344424434344333644354423645544533333435343333344433455433434543344343344433324535345725444334333336244633435336734643433423534643333443334533335344374334322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152 : vtest9 637574208 256 8192 prec152=true := by decide +kernel
private theorem cert152 : Covers 637574208 641768512 :=
  covers_eight 637574208 256 8192 prec152 (by decide) (by decide) pass152

private def prec153 : ℕ := 0x3333332343325443543433344333333333342335334344444333434435462545334332343335437335554343334343532533534324755444524334444357334564533344334354343375443444333444334333943435354534253334344445453354634323444433533345354333332635433553443442345335233434443254
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153 : vtest9 641768512 256 8192 prec153=true := by decide +kernel
private theorem cert153 : Covers 641768512 645962816 :=
  covers_eight 641768512 256 8192 prec153 (by decide) (by decide) pass153

private def prec154 : ℕ := 0x3244444336444333442533344544234535355233534443343242333453542464323333564443533333334354535433435533424535345345343352543352343432544333275333454333354354333423332442543444744332544244324354533335363243333444332335322544434243324644452243335352343533423463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154 : vtest9 645962816 256 8192 prec154=true := by decide +kernel
private theorem cert154 : Covers 645962816 650157120 :=
  covers_eight 645962816 256 8192 prec154 (by decide) (by decide) pass154

private def prec155 : ℕ := 0x4442534346355235243243333435533542443334554534334644455274334443433563233553326643536546453254342344253633452435352433323624244636434566434544336454333434333345333433332334332333433433443243432345434362433333233524445333332344334323263356542243335333336335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155 : vtest9 650157120 256 8192 prec155=true := by decide +kernel
private theorem cert155 : Covers 650157120 654351424 :=
  covers_eight 650157120 256 8192 prec155 (by decide) (by decide) pass155

private def prec156 : ℕ := 0x3345323323323445542443443333445344332342434254543456334442443236542333434335443353232433523533353845353434433463558354233365533433433553334354634444533323333334553334453434345433346323443553343254443533834323344443235533445222354333432333453545443334436435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156 : vtest9 654351424 256 8192 prec156=true := by decide +kernel
private theorem cert156 : Covers 654351424 658545728 :=
  covers_eight 654351424 256 8192 prec156 (by decide) (by decide) pass156

private def prec157 : ℕ := 0x4343333325333455444344443533333434534343364334426344656573644433433342433344344234443635353243643344444333243363326443433234445433434335363733323334245742333433444444234433334454342332344343434353454453444352533523433444464344335363243442232333333362343454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157 : vtest9 658545728 256 8192 prec157=true := by decide +kernel
private theorem cert157 : Covers 658545728 662740032 :=
  covers_eight 658545728 256 8192 prec157 (by decide) (by decide) pass157

private def prec158 : ℕ := 0x5443342324856443643443833354844442835445334465453353434333334534534562333335354434434454444435233534554464444334432535442245233643332434344444342343348423333435336543233354333443326543432362333434336325244244333342333434525437433434335553433333234345336333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158 : vtest9 662740032 256 8192 prec158=true := by decide +kernel
private theorem cert158 : Covers 662740032 666934336 :=
  covers_eight 662740032 256 8192 prec158 (by decide) (by decide) pass158

private def prec159 : ℕ := 0x3533543334543733343354265352553433343245444342443334334333335332343343334333323233335443544254432442225453453534234343245254544334334323344365323442464333453434463634334336343353333534235394353443234465353333342335354333243343535353234354443422355434423343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159 : vtest9 666934336 256 8192 prec159=true := by decide +kernel
private theorem cert159 : Covers 666934336 671128640 :=
  covers_eight 666934336 256 8192 prec159 (by decide) (by decide) pass159

private def prec160 : ℕ := 0x3444533542333434453436332344355345636544332443444234336354342443547334544354437446353464436564335265546334453324334344342424524434443334343544342367343343355336333245344343344555734533335333443434544542444423447334333344643443332343234344333434455443335434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160 : vtest9 671128640 256 8192 prec160=true := by decide +kernel
private theorem cert160 : Covers 671128640 675322944 :=
  covers_eight 671128640 256 8192 prec160 (by decide) (by decide) pass160

private def prec161 : ℕ := 0x4243463332643344234432336444353455443343544355234635424343523333425533333343464534437353343343533344332335533554356432324343345452335434334464433444243233434323474644434343353343333365345445339533434375242423333632473234335544343243453453353333335442643423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161 : vtest9 675322944 256 8192 prec161=true := by decide +kernel
private theorem cert161 : Covers 675322944 679517248 :=
  covers_eight 675322944 256 8192 prec161 (by decide) (by decide) pass161

private def prec162 : ℕ := 0x5343453534323336243345224455343334333433333634335233235453435444644453544443333343334334342465523243534233442344344455343733235433466333323333533254334434334333445343333344444633434344332444376344353434343443323524333335234354445343244234434544433456243434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162 : vtest9 679517248 256 8192 prec162=true := by decide +kernel
private theorem cert162 : Covers 679517248 683711552 :=
  covers_eight 679517248 256 8192 prec162 (by decide) (by decide) pass162

private def prec163 : ℕ := 0x6443333353523433344253633422432432444334323333443333535433242345346432436423434343533433333369344634435423445345244433432444338322434634344343233334444334463443322563333223334344334333354343245442333233433643335335473425334527454354343333753544423342342433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163 : vtest9 683711552 256 8192 prec163=true := by decide +kernel
private theorem cert163 : Covers 683711552 687905856 :=
  covers_eight 683711552 256 8192 prec163 (by decide) (by decide) pass163

private def prec164 : ℕ := 0x4733445444444444344445434434522544436423433544523452444542353444344332526464464333433244346422324364454333433343534445243243343443434444542443335333344343563333343434435364433523332244333434442424236543354334744322533452533333333423473343334544543333446243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164 : vtest9 687905856 256 8192 prec164=true := by decide +kernel
private theorem cert164 : Covers 687905856 692100160 :=
  covers_eight 687905856 256 8192 prec164 (by decide) (by decide) pass164

private def prec165 : ℕ := 0x3335323334222443253443454324443645433254433346433453344434573354344454445535334333323344334226734334324444553333343443452354434444332433433433332442233546544236436344353344543333634433333534324735443445464343534355443353454534343334434554435433532335343344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165 : vtest9 692100160 256 8192 prec165=true := by decide +kernel
private theorem cert165 : Covers 692100160 696294464 :=
  covers_eight 692100160 256 8192 prec165 (by decide) (by decide) pass165

private def prec166 : ℕ := 0x2435243443333363342434344343434235443633355362334233444356543344423546532444333733454343264372344622333443345232532353343433265635554433344343334443336544333433422462533535434232245663333534233348533424443336352433553433333534234435523422333543433334343243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166 : vtest9 696294464 256 8192 prec166=true := by decide +kernel
private theorem cert166 : Covers 696294464 700488768 :=
  covers_eight 696294464 256 8192 prec166 (by decide) (by decide) pass166

private def prec167 : ℕ := 0x5435433464734444322243333443324365343633436334472245535333333422654554746335433457345446526463543424552354344343334353263454344243353433343335342423343327735735434453434322354435254532345333333544343543343343342334352333442433434344334343242544344453453334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167 : vtest9 700488768 256 8192 prec167=true := by decide +kernel
private theorem cert167 : Covers 700488768 704683072 :=
  covers_eight 700488768 256 8192 prec167 (by decide) (by decide) pass167

private def prec168 : ℕ := 0x2342342443344323432332334333424333348433246445523273433334525445354332363333375554243454324443622624322334334643434443344643343444254353245343245334435245245423343444465633324444323452324434433352432544533453343444334343443335324422232653323243333433433533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168 : vtest9 704683072 256 8192 prec168=true := by decide +kernel
private theorem cert168 : Covers 704683072 708877376 :=
  covers_eight 704683072 256 8192 prec168 (by decide) (by decide) pass168

private def prec169 : ℕ := 0x3636433424344443535337372333535444423323344334337433424434643322334433645235522333342333444334344143445533323724473423334442363373353344344455632334343355344654443335263343243443456453543255234423432324452245234433434353423364344355442422232563373854344244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169 : vtest9 708877376 256 8192 prec169=true := by decide +kernel
private theorem cert169 : Covers 708877376 713071680 :=
  covers_eight 708877376 256 8192 prec169 (by decide) (by decide) pass169

private def prec170 : ℕ := 0x6553433345452444343245463333443563334434434444363424334444343634523424643353453336447332252424443333333333432324246344344233334343364544334333434432433452333463545532543636545534323344233336452344334433434433473343534332534353434333333234335343332343323364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170 : vtest9 713071680 256 8192 prec170=true := by decide +kernel
private theorem cert170 : Covers 713071680 717265984 :=
  covers_eight 713071680 256 8192 prec170 (by decide) (by decide) pass170

private def prec171 : ℕ := 0x4345443553232353334333434423635334533233333224333647235344434663334352734534433336233343533533323333443563435235334433444437533434323435526333643443544446324233534335353236335443333522442337424533344335323453334373423264344434445433536423563534334344333324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171 : vtest9 717265984 256 8192 prec171=true := by decide +kernel
private theorem cert171 : Covers 717265984 721460288 :=
  covers_eight 717265984 256 8192 prec171 (by decide) (by decide) pass171

private def prec172 : ℕ := 0x33323445333553424354433345555255233372334443444234445243543526473543243533433333422343234333744334534443364435535433335324446343353334443453454333533323333442a4323333453344354352454337453233325436333422344643344522353332434434455364343635442334233335535344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172 : vtest9 721460288 256 8192 prec172=true := by decide +kernel
private theorem cert172 : Covers 721460288 725654592 :=
  covers_eight 721460288 256 8192 prec172 (by decide) (by decide) pass172

private def prec173 : ℕ := 0x444543433444454342344433542353524553334344446433353546564333333425333333233444333445433524354353344352232253335544454553332342334323353334333324423553333434444433454556324333544633224543355243443332523343344547353355434443343432544456e255332455443433332354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173 : vtest9 725654592 256 8192 prec173=true := by decide +kernel
private theorem cert173 : Covers 725654592 729848896 :=
  covers_eight 725654592 256 8192 prec173 (by decide) (by decide) pass173

private def prec174 : ℕ := 0x4433343443343435453433534424343356333444353322434343334233434324344232234334556542325534243346234733654333345435445275334333644242344444355232624354533354433534323445443332442343423653334554235335333333344356433326423553443234333447335345333323335345542334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174 : vtest9 729848896 256 8192 prec174=true := by decide +kernel
private theorem cert174 : Covers 729848896 734043200 :=
  covers_eight 729848896 256 8192 prec174 (by decide) (by decide) pass174

private def prec175 : ℕ := 0x5333353334445348523334354454354335434423244234344444434433343444433244343452433363234333644335453343332444424534323334433243332343333343454334343454442332344533534453474343432433343444433424343333242444333333433433333436434442453434333433424433654332443424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175 : vtest9 734043200 256 8192 prec175=true := by decide +kernel
private theorem cert175 : Covers 734043200 738237504 :=
  covers_eight 734043200 256 8192 prec175 (by decide) (by decide) pass175

private def prec176 : ℕ := 0x3543463644535432344432464444234334434335333443245434433343333326344322543344435354435427334335323446433355233654344244343534443443353363443334534333434326332344144335333433444423343245434333364332435474233333333532343333434534333355332533344343334443233345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176 : vtest9 738237504 256 8192 prec176=true := by decide +kernel
private theorem cert176 : Covers 738237504 742431808 :=
  covers_eight 738237504 256 8192 prec176 (by decide) (by decide) pass176

private def prec177 : ℕ := 0x533542563245233254337464364454343434444434443333332444543333343544344a433235354346434424535432443332344354542344434543222532423334434254424323673354323443553243434324533232434454343353323343332333633334433362433253433332442434433534332234223334642234554433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177 : vtest9 742431808 256 8192 prec177=true := by decide +kernel
private theorem cert177 : Covers 742431808 746626112 :=
  covers_eight 742431808 256 8192 prec177 (by decide) (by decide) pass177

private def prec178 : ℕ := 0x7245335454234333364433335334433453463362763235334433443232223353333544333324335435344533535325523234444364423443333254553436249424234234754473342344362373434635533337245263423324344343434433424356232434265442435236533445424332334433552344232323341432433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178 : vtest9 746626112 256 8192 prec178=true := by decide +kernel
private theorem cert178 : Covers 746626112 750820416 :=
  covers_eight 746626112 256 8192 prec178 (by decide) (by decide) pass178

private def prec179 : ℕ := 0x3446342354325332444443433333522636433343353436442534346453344363323435335533333333343424435335744533744433342654234234343442422424344344333443433433345323532343534343433763535443355364234343433333234467233433334332354335335334374432444433333243466433834373
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179 : vtest9 750820416 256 8192 prec179=true := by decide +kernel
private theorem cert179 : Covers 750820416 755014720 :=
  covers_eight 750820416 256 8192 prec179 (by decide) (by decide) pass179

private def prec180 : ℕ := 0x3332536425222333434423253443344833344452344343433363342343436544935343355333664644433343335443534454344236454344334355444346433345363353445243443344444444434424425344433324434634454323552255236333333544445533343534352434343443373424542353434444435323253455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180 : vtest9 755014720 256 8192 prec180=true := by decide +kernel
private theorem cert180 : Covers 755014720 759209024 :=
  covers_eight 755014720 256 8192 prec180 (by decide) (by decide) pass180

private def prec181 : ℕ := 0x4433345354334343633223444353453424434425232334423253454323245435347234464344324333533332533243453333454535437243233433433233354333334433356443653434433242556443546353234424243442343433445235444333464333534433433433443243553473334232344323433653322345333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181 : vtest9 759209024 256 8192 prec181=true := by decide +kernel
private theorem cert181 : Covers 759209024 763403328 :=
  covers_eight 759209024 256 8192 prec181 (by decide) (by decide) pass181

private def prec182 : ℕ := 0x3563274343464745232353534343423533434334553432434442635343645543564443434335334234244335732354333332332343726324434363453343565354643474332443323435835432255334454444453343345545433263335532325233544335532233433345354332434333537444435432332235453244253524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182 : vtest9 763403328 256 8192 prec182=true := by decide +kernel
private theorem cert182 : Covers 763403328 767597632 :=
  covers_eight 763403328 256 8192 prec182 (by decide) (by decide) pass182

private def prec183 : ℕ := 0x3453533334535342335445334635334232533243443343333445534333434353336346336234334434443426433346534536333333333345343337433336452333544743233432343552443654444683453544546435434333534333434634454244365343333334535563343333333333635254323632343433264333345433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183 : vtest9 767597632 256 8192 prec183=true := by decide +kernel
private theorem cert183 : Covers 767597632 771791936 :=
  covers_eight 767597632 256 8192 prec183 (by decide) (by decide) pass183

private def prec184 : ℕ := 0x4343333334444334524452343343383433355344564644342434334444443532424334343284425234424335433334532354633344333435433364433333333434224325442474344424334444364443352334435443425343244443333545333442432442335333345342335433443344443543243622433522334643243434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184 : vtest9 771791936 256 8192 prec184=true := by decide +kernel
private theorem cert184 : Covers 771791936 775986240 :=
  covers_eight 771791936 256 8192 prec184 (by decide) (by decide) pass184

private def prec185 : ℕ := 0x4365323264342244423343433644266423324433343524433334344554534584443425353553334525354333444433343433344432334235234332333333835323352434434432333455334543344254327353425343224363474434444443332554333244623433434436554633444355435543463432525432523333334465
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185 : vtest9 775986240 256 8192 prec185=true := by decide +kernel
private theorem cert185 : Covers 775986240 780180544 :=
  covers_eight 775986240 256 8192 prec185 (by decide) (by decide) pass185

private def prec186 : ℕ := 0x5643234452333643432353544443252324353444335334436332434455435423464452333343633223333452444433353436633423333434443333334434333333343643433523343423333333643334443343433353434336243533323333344436467534434243242433334323333436434234434435433343635242433542
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186 : vtest9 780180544 256 8192 prec186=true := by decide +kernel
private theorem cert186 : Covers 780180544 784374848 :=
  covers_eight 780180544 256 8192 prec186 (by decide) (by decide) pass186

private def prec187 : ℕ := 0x3434453444543332434445344333333433443333433243433424454625433533345423335343425373233232332364444457444423326224344523833357334443545344433423343334343234534534343334234533463433332444443354333544334423442344433533624344533345543544534424452324246543335434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187 : vtest9 784374848 256 8192 prec187=true := by decide +kernel
private theorem cert187 : Covers 784374848 788569152 :=
  covers_eight 784374848 256 8192 prec187 (by decide) (by decide) pass187

private def prec188 : ℕ := 0x3345243632632333434642363333745453553433334434336433534335643455344334434334325435444343334342443342544325634545323444434433433545433553254446343444345443534543335624253332233543433345334433233446374323343433333433573343334344533543644445333435345424425443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188 : vtest9 788569152 256 8192 prec188=true := by decide +kernel
private theorem cert188 : Covers 788569152 792763456 :=
  covers_eight 788569152 256 8192 prec188 (by decide) (by decide) pass188

private def prec189 : ℕ := 0x3334344643454438543333436344533342336532373444434333536324433324324433223546344364654232333343493323323373242357423333545434334344232356454333475433232464434424333334665433343433435434654346623434445233334345333423443343223333443343353443334323232433324632
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189 : vtest9 792763456 256 8192 prec189=true := by decide +kernel
private theorem cert189 : Covers 792763456 796957760 :=
  covers_eight 792763456 256 8192 prec189 (by decide) (by decide) pass189

private def prec190 : ℕ := 0x4533333344454444443534333533343324245433544334646434334433334333344566355454654324334333336463324433333324334433324645443324355543364444324333635354362423533344337333333335433444454234355433325333443344545632234533557352245335333353333363233524354353332224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190 : vtest9 796957760 256 8192 prec190=true := by decide +kernel
private theorem cert190 : Covers 796957760 801152064 :=
  covers_eight 796957760 256 8192 prec190 (by decide) (by decide) pass190

private def prec191 : ℕ := 0x3348443443433343343643432332344234452443342355335533333435735833235333246543235445464343652333636332443433543344423453543533333343343434236632353352332544325334444356534245335432534364336373434623335353333542343333433534335543234443534333233923355364253333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191 : vtest9 801152064 256 8192 prec191=true := by decide +kernel
private theorem cert191 : Covers 801152064 805346368 :=
  covers_eight 801152064 256 8192 prec191 (by decide) (by decide) pass191

private def prec192 : ℕ := 0x6423334333533333342444334433325544354322345342334344334234434354755536352323443333337642343343333355333443434543454553462343343344254442433423323324436344536543535354333455533553343533433653343454353333354433343324433425532343333544233334333343523334365234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192 : vtest9 805346368 256 8192 prec192=true := by decide +kernel
private theorem cert192 : Covers 805346368 809540672 :=
  covers_eight 805346368 256 8192 prec192 (by decide) (by decide) pass192

private def prec193 : ℕ := 0x3333333233343354344443633325334345333642333354243543534534356233334343363234332233344725234334445344443442332664343333434245433453456324336437345632223324435233432333434233343433334424333443344425423345345434432443437443423426543434325454233336433234453423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193 : vtest9 809540672 256 8192 prec193=true := by decide +kernel
private theorem cert193 : Covers 809540672 813734976 :=
  covers_eight 809540672 256 8192 prec193 (by decide) (by decide) pass193

private def prec194 : ℕ := 0x2433324434224332346434333442432442433343443454534553438332344334454563543354354456343443334442232434533424344555655335243433333333355443354334333355324432334344435344433343643534534433333524345433325444533424234344352433432534534335223443433333333244653453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194 : vtest9 813734976 256 8192 prec194=true := by decide +kernel
private theorem cert194 : Covers 813734976 817929280 :=
  covers_eight 813734976 256 8192 prec194 (by decide) (by decide) pass194

private def prec195 : ℕ := 0x2546444334424334633432524332454356433344533343425443343442345632533312333434333433342344345334433443523643283253444345234333335234453323433444324422535343323534363223364333444233344345276454353465345354435365544434333523332454634333343444334433424443543335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195 : vtest9 817929280 256 8192 prec195=true := by decide +kernel
private theorem cert195 : Covers 817929280 822123584 :=
  covers_eight 817929280 256 8192 prec195 (by decide) (by decide) pass195

private def prec196 : ℕ := 0x6345434223313534253433543344335433342433362323344354423444565335436545433423443434332433355243644435444434243342443854443333442432232554424464335343333344335344222435343233344343544334334553334445234333534322353343444433434453365444644494434324544436333354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196 : vtest9 822123584 256 8192 prec196=true := by decide +kernel
private theorem cert196 : Covers 822123584 826317888 :=
  covers_eight 822123584 256 8192 prec196 (by decide) (by decide) pass196

private def prec197 : ℕ := 0x5353324443344332333442435323333423354333354447342554332242323323342435463334343342353255333433432337333634444332353235344325643453354543545333445635363342445353344434433622443632435544434373353446337353334345462423433542344563333533325423433334433544642574
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197 : vtest9 826317888 256 8192 prec197=true := by decide +kernel
private theorem cert197 : Covers 826317888 830512192 :=
  covers_eight 826317888 256 8192 prec197 (by decide) (by decide) pass197

private def prec198 : ℕ := 0x4435232554343425334434543255254323342483335343545353323435323435332334533434433355444434534474444475523532444335434234433436444344536244343444424425242432344433244333322464334323633325454342335523443354234334323453234563345322443333233335342343335445352423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198 : vtest9 830512192 256 8192 prec198=true := by decide +kernel
private theorem cert198 : Covers 830512192 834706496 :=
  covers_eight 830512192 256 8192 prec198 (by decide) (by decide) pass198

private def prec199 : ℕ := 0x2533334334345334435434434344733342353234532344333433343334235534364433243343246342557345635433646352333632333323333643433334423442333344333453343454233333336333424633334323342633523534723332443334443254343332535543633544343634332335323444364234343444235343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199 : vtest9 834706496 256 8192 prec199=true := by decide +kernel
private theorem cert199 : Covers 834706496 838900800 :=
  covers_eight 834706496 256 8192 prec199 (by decide) (by decide) pass199

private def prec200 : ℕ := 0x3543432344265443434242443634453553533434444335384432533433354435443333633525433433243344333542344343342324334444334454633323733333363545354333643333442338433533334336434334534434353545333583654542333355444533342343423432242354333633333274443353264425333443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200 : vtest9 838900800 256 8192 prec200=true := by decide +kernel
private theorem cert200 : Covers 838900800 843095104 :=
  covers_eight 838900800 256 8192 prec200 (by decide) (by decide) pass200

private def prec201 : ℕ := 0x3542544353443243422335343343333335345453445343233344352233333334353432543434433345332333444344335454333453455432434433232344333343333545534323437343433345323433424332222443353354436235355433233333644333244322434534343434454433424434633435333435432433543433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201 : vtest9 843095104 256 8192 prec201=true := by decide +kernel
private theorem cert201 : Covers 843095104 847289408 :=
  covers_eight 843095104 256 8192 prec201 (by decide) (by decide) pass201

private def prec202 : ℕ := 0x4344225343435353434333545324333333533347443544444333434343453335553353333445644435353332443543353335633345344534222333534335345533323344237345433433346354442423333333334346454325338443325243335423254234427363424533435442344353425342533639433346447335456433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202 : vtest9 847289408 256 8192 prec202=true := by decide +kernel
private theorem cert202 : Covers 847289408 851483712 :=
  covers_eight 847289408 256 8192 prec202 (by decide) (by decide) pass202

private def prec203 : ℕ := 0x3365324443443345433333423343344545235223344342334534345332432433334553334343432334235432663343343445532233336523334455444335334432444235422463444334433454442444244543333543232234342434433424533433535234423333433344633333444333335442333343323354445323453344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203 : vtest9 851483712 256 8192 prec203=true := by decide +kernel
private theorem cert203 : Covers 851483712 855678016 :=
  covers_eight 851483712 256 8192 prec203 (by decide) (by decide) pass203

private def prec204 : ℕ := 0x4435434474355332524343443233445533334334553444434335453337363433433432533343333338254324283433224534335553543443363454333344442334442435333534332435333453422332443236543233454423453433554454543344753353426233322444346554433323243334323354343543643454523334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204 : vtest9 855678016 256 8192 prec204=true := by decide +kernel
private theorem cert204 : Covers 855678016 859872320 :=
  covers_eight 855678016 256 8192 prec204 (by decide) (by decide) pass204

private def prec205 : ℕ := 0x5323334243323333342434334342334344433343333343344333353356433332333443433533434234342332343333442653446544332363433332442648234223533323533353435444234323443434334623465443455373334343442234523527253533444335343343342343333532454355345534445333444543a23433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205 : vtest9 859872320 256 8192 prec205=true := by decide +kernel
private theorem cert205 : Covers 859872320 864066624 :=
  covers_eight 859872320 256 8192 prec205 (by decide) (by decide) pass205

private def prec206 : ℕ := 0x4343342343334443343343323335562445464333445543524644233654343462256443354354234463448424436452334433543423334544353333354345533643243343a54233536234524434435332343342454355343434336233443435435543334443433233533341453255345544333433334432443342433644234334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206 : vtest9 864066624 256 8192 prec206=true := by decide +kernel
private theorem cert206 : Covers 864066624 868260928 :=
  covers_eight 864066624 256 8192 prec206 (by decide) (by decide) pass206

private def prec207 : ℕ := 0x3422434264344825545253433733435553334334544364454423434333323435452344435363433534334334643433353334335534444344533432233644334234444334334342533433334352325334453433334442454333442243533643434335445434223332433432433333334354333634533333332345334535434573
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207 : vtest9 868260928 256 8192 prec207=true := by decide +kernel
private theorem cert207 : Covers 868260928 872455232 :=
  covers_eight 868260928 256 8192 prec207 (by decide) (by decide) pass207

private def prec208 : ℕ := 0x5333344444333633333553443432323444343733433324233333634424324347353354333345524544445335333433333433462333343323443492333323434353433333343332324355452454424323232364464423343354445324442334446444433443233326353354253352345346333423324442444535333332355442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208 : vtest9 872455232 256 8192 prec208=true := by decide +kernel
private theorem cert208 : Covers 872455232 876649536 :=
  covers_eight 872455232 256 8192 prec208 (by decide) (by decide) pass208

private def prec209 : ℕ := 0x2453343383243343463556334442314333443254334632534334254323433233442332334334343434443352534443454544434335633525333426443333343444445254446453433323343363233363444433323354333244444348334223432442533364333433353444534354462343324433335454463343423433443353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209 : vtest9 876649536 256 8192 prec209=true := by decide +kernel
private theorem cert209 : Covers 876649536 880843840 :=
  covers_eight 876649536 256 8192 prec209 (by decide) (by decide) pass209

private def prec210 : ℕ := 0x2334234354543333534533333234334333553553343434434332432364232533444336543343433544533334334444233253343222534444443346333563533332444334434333523425224454434553333463374334344324332333334352524433444343263555343433452333234532333335745263433244263334425233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210 : vtest9 880843840 256 8192 prec210=true := by decide +kernel
private theorem cert210 : Covers 880843840 885038144 :=
  covers_eight 880843840 256 8192 prec210 (by decide) (by decide) pass210

private def prec211 : ℕ := 0x2333453334334334434433344232532334333424243334444343423323534232433332534334344533343333324433336353453442343333435243724325332233435244443443424233223644334334435435452333424442234254444344334442433444433423333444434344543344444437334332343244444343423483
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211 : vtest9 885038144 256 8192 prec211=true := by decide +kernel
private theorem cert211 : Covers 885038144 889232448 :=
  covers_eight 885038144 256 8192 prec211 (by decide) (by decide) pass211

private def prec212 : ℕ := 0x4343722354324344327444533333343453353434333535445363335244534243443323434343345243435333354333345424532342434344444333333334444643434434444333623434334634343334234235433235363434343353463436433243333364333336433334336323335344345333255334323444244365433423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212 : vtest9 889232448 256 8192 prec212=true := by decide +kernel
private theorem cert212 : Covers 889232448 893426752 :=
  covers_eight 889232448 256 8192 prec212 (by decide) (by decide) pass212

private def prec213 : ℕ := 0x354333334423333244354353434334343543344434554332223383234352442333344334554364225423334345333562443434343336334344623323325533332343334442333353532444332434353333453335553333442544353b343433333383333332345343626334543335373423553235334234343344522346634343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213 : vtest9 893426752 256 8192 prec213=true := by decide +kernel
private theorem cert213 : Covers 893426752 897621056 :=
  covers_eight 893426752 256 8192 prec213 (by decide) (by decide) pass213

private def prec214 : ℕ := 0x4453333364533365434343344433333332434434224633344435324354543435333445442444333245435433343334232443454263443435434634632234324654344233344543445634334433344333326433345334363374545333354344233333424445364335555335333234444444445543443244324435445444434475
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214 : vtest9 897621056 256 8192 prec214=true := by decide +kernel
private theorem cert214 : Covers 897621056 901815360 :=
  covers_eight 897621056 256 8192 prec214 (by decide) (by decide) pass214

private def prec215 : ℕ := 0x434354433b36544465253533653423543444234534435543223224255454423454342243343333343222323433643253464932346333333a357642534344332253324335433333433323344343525343333334233734322343536344334243233343433572543544352533434343434533465333345245342533423353334446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215 : vtest9 901815360 256 8192 prec215=true := by decide +kernel
private theorem cert215 : Covers 901815360 906009664 :=
  covers_eight 901815360 256 8192 prec215 (by decide) (by decide) pass215

private def prec216 : ℕ := 0x3363344342424336223224433322434343443234436254343343423634423445433264332543436443343324354533539334342473523534333445743563365333334543436344424543434352446346444354245324334435462331543643354255436545534236542433454444433534343355253544243353343534434564
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216 : vtest9 906009664 256 8192 prec216=true := by decide +kernel
private theorem cert216 : Covers 906009664 910203968 :=
  covers_eight 906009664 256 8192 prec216 (by decide) (by decide) pass216

private def prec217 : ℕ := 0x3445343325533534352354324763345333443433353634743353245434634544563434334346233353434333336343343333425334334334553336332336324422343233634352233544533433436235363463334266435443364445434254443333444332333344345322383843344353365433434555423434444534332434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217 : vtest9 910203968 256 8192 prec217=true := by decide +kernel
private theorem cert217 : Covers 910203968 914398272 :=
  covers_eight 910203968 256 8192 prec217 (by decide) (by decide) pass217

private def prec218 : ℕ := 0x3624346356433243156333653333535334243342486364454653233443443655234333434334343252434564463434443444533726324534434445334343453332432464442235434334443339343234534343343233555533353464522324332265543453434333336436544534353235344444453333344245344245434454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218 : vtest9 914398272 256 8192 prec218=true := by decide +kernel
private theorem cert218 : Covers 914398272 918592576 :=
  covers_eight 914398272 256 8192 prec218 (by decide) (by decide) pass218

private def prec219 : ℕ := 0x3434333463555333533474333133224234444332345533345333465343424333344534333243544335333634443532433345233454334433232344434244334444333248433434333346427343332364342232543353334633335343553453336343443345273424433442645423432432525453456425334332344333343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219 : vtest9 918592576 256 8192 prec219=true := by decide +kernel
private theorem cert219 : Covers 918592576 922786880 :=
  covers_eight 918592576 256 8192 prec219 (by decide) (by decide) pass219

private def prec220 : ℕ := 0x4342325333432454433536634253484355345433444443444535434344333424444642443345334333443234333223433364353334354253233532433633344463433443336443325433344343343432333444333333234333723332243333446433544545364234534534343334553443344343244322343333333434335224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220 : vtest9 922786880 256 8192 prec220=true := by decide +kernel
private theorem cert220 : Covers 922786880 926981184 :=
  covers_eight 922786880 256 8192 prec220 (by decide) (by decide) pass220

private def prec221 : ℕ := 0x3453244342344334262533523333444336254453343334544436343546334344455333443334574444343434465224354353263246435534335664333535324334338364433334345524433344336443544334443543443253433444353336344424544345435363244333633226323352233345434435236556343433434323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221 : vtest9 926981184 256 8192 prec221=true := by decide +kernel
private theorem cert221 : Covers 926981184 931175488 :=
  covers_eight 926981184 256 8192 prec221 (by decide) (by decide) pass221

private def prec222 : ℕ := 0x2444354424344453434353734533343334645432424444432223333454433445333443234444433433223344422453244434333523453234463434363533444533243453342433323343434433343333442424343463533334324423374544223452433436433433353332443444443537433443342453334524343433342344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222 : vtest9 931175488 256 8192 prec222=true := by decide +kernel
private theorem cert222 : Covers 931175488 935369792 :=
  covers_eight 931175488 256 8192 prec222 (by decide) (by decide) pass222

private def prec223 : ℕ := 0x3324434333543343347442424254324354233334246344244433523322333345426323354343323324333324543543334333444334524453363233423434342324645454334423343334334332424332644235334334735345444833533445353333332526645333223533343733332335336434435426223323324433332233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223 : vtest9 935369792 256 8192 prec223=true := by decide +kernel
private theorem cert223 : Covers 935369792 939564096 :=
  covers_eight 935369792 256 8192 prec223 (by decide) (by decide) pass223

private def prec224 : ℕ := 0x4465535333565525654322444334334344444333453335533444334334433323433323333432523334443545543633343333334444534323334344443453733343424454323454523433535343334245645236253454633333364333554343342436335433332524353435233342332434734435354233543335363353434243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224 : vtest9 939564096 256 8192 prec224=true := by decide +kernel
private theorem cert224 : Covers 939564096 943758400 :=
  covers_eight 939564096 256 8192 prec224 (by decide) (by decide) pass224

private def prec225 : ℕ := 0x42345423443424222345753454543424343523534344333433352453324443432233a3445634433233542453322633333444633333334355643322433343342444243533333343533433424233334322443336434453435334433543633333535245443233645323543534342243334433464424333864444323254444334332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225 : vtest9 943758400 256 8192 prec225=true := by decide +kernel
private theorem cert225 : Covers 943758400 947952704 :=
  covers_eight 943758400 256 8192 prec225 (by decide) (by decide) pass225

private def prec226 : ℕ := 0x4349343422334333645323326335433443386433343435333222333435336333344324343332555453444333332364434433265433343434433343332443345354544542345335533344344343422542347333333343434532633323333332353244434354243553243463344342374333334443734546434563443333434336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226 : vtest9 947952704 256 8192 prec226=true := by decide +kernel
private theorem cert226 : Covers 947952704 952147008 :=
  covers_eight 947952704 256 8192 prec226 (by decide) (by decide) pass226

private def prec227 : ℕ := 0x4344264234434433233352323224444334454444443333343453343234434363344333343434333322833443343346343322344544423364434432534336353334334434442443443344433542344433445432354434233224453445445455333465464453836335434344333347324342334433535434245433553343554423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227 : vtest9 952147008 256 8192 prec227=true := by decide +kernel
private theorem cert227 : Covers 952147008 956341312 :=
  covers_eight 952147008 256 8192 prec227 (by decide) (by decide) pass227

private def prec228 : ℕ := 0x3342356544433736424324436543333633524333423333344335436536333344354643332356343435542444324434343635333343654323244434732253333423533343442333324534343343335324353353333443334564344423362334344432343343454424442355647434433362544665433553434344523443452334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228 : vtest9 956341312 256 8192 prec228=true := by decide +kernel
private theorem cert228 : Covers 956341312 960535616 :=
  covers_eight 956341312 256 8192 prec228 (by decide) (by decide) pass228

private def prec229 : ℕ := 0x6243443534334333445333335335343438463534443333444333443443245343343344433453444434435443833433353333343233444533323333453334443443454443564444443344443223333345333242333624434645532335442534344332322335344235453343235423333423544344354344643433443243653332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229 : vtest9 960535616 256 8192 prec229=true := by decide +kernel
private theorem cert229 : Covers 960535616 964729920 :=
  covers_eight 960535616 256 8192 prec229 (by decide) (by decide) pass229

private def prec230 : ℕ := 0x4633233336544426553432334336437455333325363433334443235426362344253643243533434543373424354334335355645345233535453444434343253233433763334443533333444364455355473333343343334333544433444442342335633254633235334233433354334233554254354423222443553566344334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230 : vtest9 964729920 256 8192 prec230=true := by decide +kernel
private theorem cert230 : Covers 964729920 968924224 :=
  covers_eight 964729920 256 8192 prec230 (by decide) (by decide) pass230

private def prec231 : ℕ := 0x3354233433533433434334342443423333323433533233435434653453244343434353524442353432633334344553334352223433344235452353334343543445744233334338446324443334434343343444444454435444444434434545334224453346324435535354533234433433242333463333235566442335535532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231 : vtest9 968924224 256 8192 prec231=true := by decide +kernel
private theorem cert231 : Covers 968924224 973118528 :=
  covers_eight 968924224 256 8192 prec231 (by decide) (by decide) pass231

private def prec232 : ℕ := 0x3433333434343444444434342335215244334242334474334345424354345444435454332343434533436324342323543434233434455523255332543422423326336434375345453733233243324433233533444353447343343364342424434332553333423334532353233535343633264552424425333564432625233234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232 : vtest9 973118528 256 8192 prec232=true := by decide +kernel
private theorem cert232 : Covers 973118528 977312832 :=
  covers_eight 973118528 256 8192 prec232 (by decide) (by decide) pass232

private def prec233 : ℕ := 0x2353343433253333534234334228353343344364433336344433443534334434342442424434533335432335353733353358663435332533353232433823453353543253444342323353363634363533734553434444333245425425334235234343234243434433333372324346324333534433655334343352553443345333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233 : vtest9 977312832 256 8192 prec233=true := by decide +kernel
private theorem cert233 : Covers 977312832 981507136 :=
  covers_eight 977312832 256 8192 prec233 (by decide) (by decide) pass233

private def prec234 : ℕ := 0x3453534744433444435435334336464344354353243333545424533245554424234334443334334533443432334444323343334334244243373456342235522433434273334433433433383543557324434633233343344346353453445333363355344334343333345245433345545443333434444244435323325443445353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234 : vtest9 981507136 256 8192 prec234=true := by decide +kernel
private theorem cert234 : Covers 981507136 985701440 :=
  covers_eight 981507136 256 8192 prec234 (by decide) (by decide) pass234

private def prec235 : ℕ := 0x3444343323733364443334423646463453442355444334344344533553232744342234324433433334233335433535253463433353334433233245362464343434543432322533443453544243333553154346423343243333434333348363433343433434332332543422423244342324343434534445263664424454334343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235 : vtest9 985701440 256 8192 prec235=true := by decide +kernel
private theorem cert235 : Covers 985701440 989895744 :=
  covers_eight 985701440 256 8192 prec235 (by decide) (by decide) pass235

private def prec236 : ℕ := 0x4344326344333433352345443532433352453344624537623333452453437444334233444343335273424423436233354443524947354343343446334345423433334233323332546443327253334433353335434334723435333345343433524232333254243343242334333337535334432254534235346434334646532544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236 : vtest9 989895744 256 8192 prec236=true := by decide +kernel
private theorem cert236 : Covers 989895744 994090048 :=
  covers_eight 989895744 256 8192 prec236 (by decide) (by decide) pass236

private def prec237 : ℕ := 0x6374345236434433333224354335435333535344335363323343353544363432454453433653432432334334743643232255524323435545434533364234442333444334327243334644365363543353443333433363333333453354333433333445344253332443833343532333553443344343344343353344453333544445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237 : vtest9 994090048 256 8192 prec237=true := by decide +kernel
private theorem cert237 : Covers 994090048 998284352 :=
  covers_eight 994090048 256 8192 prec237 (by decide) (by decide) pass237

private def prec238 : ℕ := 0x4343523333343344633245342234543345363243374354635534332523338434333423443343533335254456244445263345324434232343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass238 : vtest9 998284352 112 8192 prec238=true := by decide +kernel
private theorem cert238 : Covers 998284352 1000119360 :=
  covers_eight 998284352 112 8192 prec238 (by decide) (by decide) pass238

private theorem region4234304_12622912 : Covers 4234304 12622912 := covers_join cert1 cert2

private theorem region40000_12622912 : Covers 40000 12622912 := covers_join cert0 region4234304_12622912

private theorem region12622912_21011520 : Covers 12622912 21011520 := covers_join cert3 cert4

private theorem region21011520_29400128 : Covers 21011520 29400128 := covers_join cert5 cert6

private theorem region12622912_29400128 : Covers 12622912 29400128 := covers_join region12622912_21011520 region21011520_29400128

private theorem region40000_29400128 : Covers 40000 29400128 := covers_join region40000_12622912 region12622912_29400128

private theorem region33594432_41983040 : Covers 33594432 41983040 := covers_join cert8 cert9

private theorem region29400128_41983040 : Covers 29400128 41983040 := covers_join cert7 region33594432_41983040

private theorem region41983040_50371648 : Covers 41983040 50371648 := covers_join cert10 cert11

private theorem region50371648_58760256 : Covers 50371648 58760256 := covers_join cert12 cert13

private theorem region41983040_58760256 : Covers 41983040 58760256 := covers_join region41983040_50371648 region50371648_58760256

private theorem region29400128_58760256 : Covers 29400128 58760256 := covers_join region29400128_41983040 region41983040_58760256

private theorem region40000_58760256 : Covers 40000 58760256 := covers_join region40000_29400128 region29400128_58760256

private theorem region62954560_71343168 : Covers 62954560 71343168 := covers_join cert15 cert16

private theorem region58760256_71343168 : Covers 58760256 71343168 := covers_join cert14 region62954560_71343168

private theorem region71343168_79731776 : Covers 71343168 79731776 := covers_join cert17 cert18

private theorem region79731776_88120384 : Covers 79731776 88120384 := covers_join cert19 cert20

private theorem region71343168_88120384 : Covers 71343168 88120384 := covers_join region71343168_79731776 region79731776_88120384

private theorem region58760256_88120384 : Covers 58760256 88120384 := covers_join region58760256_71343168 region71343168_88120384

private theorem region88120384_96508992 : Covers 88120384 96508992 := covers_join cert21 cert22

private theorem region96508992_104897600 : Covers 96508992 104897600 := covers_join cert23 cert24

private theorem region88120384_104897600 : Covers 88120384 104897600 := covers_join region88120384_96508992 region96508992_104897600

private theorem region104897600_113286208 : Covers 104897600 113286208 := covers_join cert25 cert26

private theorem region113286208_121674816 : Covers 113286208 121674816 := covers_join cert27 cert28

private theorem region104897600_121674816 : Covers 104897600 121674816 := covers_join region104897600_113286208 region113286208_121674816

private theorem region88120384_121674816 : Covers 88120384 121674816 := covers_join region88120384_104897600 region104897600_121674816

private theorem region58760256_121674816 : Covers 58760256 121674816 := covers_join region58760256_88120384 region88120384_121674816

private theorem region40000_121674816 : Covers 40000 121674816 := covers_join region40000_58760256 region58760256_121674816

private theorem region125869120_134257728 : Covers 125869120 134257728 := covers_join cert30 cert31

private theorem region121674816_134257728 : Covers 121674816 134257728 := covers_join cert29 region125869120_134257728

private theorem region134257728_142646336 : Covers 134257728 142646336 := covers_join cert32 cert33

private theorem region142646336_151034944 : Covers 142646336 151034944 := covers_join cert34 cert35

private theorem region134257728_151034944 : Covers 134257728 151034944 := covers_join region134257728_142646336 region142646336_151034944

private theorem region121674816_151034944 : Covers 121674816 151034944 := covers_join region121674816_134257728 region134257728_151034944

private theorem region151034944_159423552 : Covers 151034944 159423552 := covers_join cert36 cert37

private theorem region159423552_167812160 : Covers 159423552 167812160 := covers_join cert38 cert39

private theorem region151034944_167812160 : Covers 151034944 167812160 := covers_join region151034944_159423552 region159423552_167812160

private theorem region167812160_176200768 : Covers 167812160 176200768 := covers_join cert40 cert41

private theorem region176200768_184589376 : Covers 176200768 184589376 := covers_join cert42 cert43

private theorem region167812160_184589376 : Covers 167812160 184589376 := covers_join region167812160_176200768 region176200768_184589376

private theorem region151034944_184589376 : Covers 151034944 184589376 := covers_join region151034944_167812160 region167812160_184589376

private theorem region121674816_184589376 : Covers 121674816 184589376 := covers_join region121674816_151034944 region151034944_184589376

private theorem region188783680_197172288 : Covers 188783680 197172288 := covers_join cert45 cert46

private theorem region184589376_197172288 : Covers 184589376 197172288 := covers_join cert44 region188783680_197172288

private theorem region197172288_205560896 : Covers 197172288 205560896 := covers_join cert47 cert48

private theorem region205560896_213949504 : Covers 205560896 213949504 := covers_join cert49 cert50

private theorem region197172288_213949504 : Covers 197172288 213949504 := covers_join region197172288_205560896 region205560896_213949504

private theorem region184589376_213949504 : Covers 184589376 213949504 := covers_join region184589376_197172288 region197172288_213949504

private theorem region213949504_222338112 : Covers 213949504 222338112 := covers_join cert51 cert52

private theorem region222338112_230726720 : Covers 222338112 230726720 := covers_join cert53 cert54

private theorem region213949504_230726720 : Covers 213949504 230726720 := covers_join region213949504_222338112 region222338112_230726720

private theorem region230726720_239115328 : Covers 230726720 239115328 := covers_join cert55 cert56

private theorem region239115328_247503936 : Covers 239115328 247503936 := covers_join cert57 cert58

private theorem region230726720_247503936 : Covers 230726720 247503936 := covers_join region230726720_239115328 region239115328_247503936

private theorem region213949504_247503936 : Covers 213949504 247503936 := covers_join region213949504_230726720 region230726720_247503936

private theorem region184589376_247503936 : Covers 184589376 247503936 := covers_join region184589376_213949504 region213949504_247503936

private theorem region121674816_247503936 : Covers 121674816 247503936 := covers_join region121674816_184589376 region184589376_247503936

private theorem region40000_247503936 : Covers 40000 247503936 := covers_join region40000_121674816 region121674816_247503936

private theorem region251698240_260086848 : Covers 251698240 260086848 := covers_join cert60 cert61

private theorem region247503936_260086848 : Covers 247503936 260086848 := covers_join cert59 region251698240_260086848

private theorem region260086848_268475456 : Covers 260086848 268475456 := covers_join cert62 cert63

private theorem region268475456_276864064 : Covers 268475456 276864064 := covers_join cert64 cert65

private theorem region260086848_276864064 : Covers 260086848 276864064 := covers_join region260086848_268475456 region268475456_276864064

private theorem region247503936_276864064 : Covers 247503936 276864064 := covers_join region247503936_260086848 region260086848_276864064

private theorem region276864064_285252672 : Covers 276864064 285252672 := covers_join cert66 cert67

private theorem region285252672_293641280 : Covers 285252672 293641280 := covers_join cert68 cert69

private theorem region276864064_293641280 : Covers 276864064 293641280 := covers_join region276864064_285252672 region285252672_293641280

private theorem region293641280_302029888 : Covers 293641280 302029888 := covers_join cert70 cert71

private theorem region302029888_310418496 : Covers 302029888 310418496 := covers_join cert72 cert73

private theorem region293641280_310418496 : Covers 293641280 310418496 := covers_join region293641280_302029888 region302029888_310418496

private theorem region276864064_310418496 : Covers 276864064 310418496 := covers_join region276864064_293641280 region293641280_310418496

private theorem region247503936_310418496 : Covers 247503936 310418496 := covers_join region247503936_276864064 region276864064_310418496

private theorem region314612800_323001408 : Covers 314612800 323001408 := covers_join cert75 cert76

private theorem region310418496_323001408 : Covers 310418496 323001408 := covers_join cert74 region314612800_323001408

private theorem region323001408_331390016 : Covers 323001408 331390016 := covers_join cert77 cert78

private theorem region331390016_339778624 : Covers 331390016 339778624 := covers_join cert79 cert80

private theorem region323001408_339778624 : Covers 323001408 339778624 := covers_join region323001408_331390016 region331390016_339778624

private theorem region310418496_339778624 : Covers 310418496 339778624 := covers_join region310418496_323001408 region323001408_339778624

private theorem region339778624_348167232 : Covers 339778624 348167232 := covers_join cert81 cert82

private theorem region348167232_356555840 : Covers 348167232 356555840 := covers_join cert83 cert84

private theorem region339778624_356555840 : Covers 339778624 356555840 := covers_join region339778624_348167232 region348167232_356555840

private theorem region356555840_364944448 : Covers 356555840 364944448 := covers_join cert85 cert86

private theorem region364944448_373333056 : Covers 364944448 373333056 := covers_join cert87 cert88

private theorem region356555840_373333056 : Covers 356555840 373333056 := covers_join region356555840_364944448 region364944448_373333056

private theorem region339778624_373333056 : Covers 339778624 373333056 := covers_join region339778624_356555840 region356555840_373333056

private theorem region310418496_373333056 : Covers 310418496 373333056 := covers_join region310418496_339778624 region339778624_373333056

private theorem region247503936_373333056 : Covers 247503936 373333056 := covers_join region247503936_310418496 region310418496_373333056

private theorem region377527360_385915968 : Covers 377527360 385915968 := covers_join cert90 cert91

private theorem region373333056_385915968 : Covers 373333056 385915968 := covers_join cert89 region377527360_385915968

private theorem region385915968_394304576 : Covers 385915968 394304576 := covers_join cert92 cert93

private theorem region394304576_402693184 : Covers 394304576 402693184 := covers_join cert94 cert95

private theorem region385915968_402693184 : Covers 385915968 402693184 := covers_join region385915968_394304576 region394304576_402693184

private theorem region373333056_402693184 : Covers 373333056 402693184 := covers_join region373333056_385915968 region385915968_402693184

private theorem region402693184_411081792 : Covers 402693184 411081792 := covers_join cert96 cert97

private theorem region411081792_419470400 : Covers 411081792 419470400 := covers_join cert98 cert99

private theorem region402693184_419470400 : Covers 402693184 419470400 := covers_join region402693184_411081792 region411081792_419470400

private theorem region419470400_427859008 : Covers 419470400 427859008 := covers_join cert100 cert101

private theorem region427859008_436247616 : Covers 427859008 436247616 := covers_join cert102 cert103

private theorem region419470400_436247616 : Covers 419470400 436247616 := covers_join region419470400_427859008 region427859008_436247616

private theorem region402693184_436247616 : Covers 402693184 436247616 := covers_join region402693184_419470400 region419470400_436247616

private theorem region373333056_436247616 : Covers 373333056 436247616 := covers_join region373333056_402693184 region402693184_436247616

private theorem region440441920_448830528 : Covers 440441920 448830528 := covers_join cert105 cert106

private theorem region436247616_448830528 : Covers 436247616 448830528 := covers_join cert104 region440441920_448830528

private theorem region448830528_457219136 : Covers 448830528 457219136 := covers_join cert107 cert108

private theorem region457219136_465607744 : Covers 457219136 465607744 := covers_join cert109 cert110

private theorem region448830528_465607744 : Covers 448830528 465607744 := covers_join region448830528_457219136 region457219136_465607744

private theorem region436247616_465607744 : Covers 436247616 465607744 := covers_join region436247616_448830528 region448830528_465607744

private theorem region465607744_473996352 : Covers 465607744 473996352 := covers_join cert111 cert112

private theorem region473996352_482384960 : Covers 473996352 482384960 := covers_join cert113 cert114

private theorem region465607744_482384960 : Covers 465607744 482384960 := covers_join region465607744_473996352 region473996352_482384960

private theorem region482384960_490773568 : Covers 482384960 490773568 := covers_join cert115 cert116

private theorem region490773568_499162176 : Covers 490773568 499162176 := covers_join cert117 cert118

private theorem region482384960_499162176 : Covers 482384960 499162176 := covers_join region482384960_490773568 region490773568_499162176

private theorem region465607744_499162176 : Covers 465607744 499162176 := covers_join region465607744_482384960 region482384960_499162176

private theorem region436247616_499162176 : Covers 436247616 499162176 := covers_join region436247616_465607744 region465607744_499162176

private theorem region373333056_499162176 : Covers 373333056 499162176 := covers_join region373333056_436247616 region436247616_499162176

private theorem region247503936_499162176 : Covers 247503936 499162176 := covers_join region247503936_373333056 region373333056_499162176

private theorem region40000_499162176 : Covers 40000 499162176 := covers_join region40000_247503936 region247503936_499162176

private theorem region503356480_511745088 : Covers 503356480 511745088 := covers_join cert120 cert121

private theorem region499162176_511745088 : Covers 499162176 511745088 := covers_join cert119 region503356480_511745088

private theorem region511745088_520133696 : Covers 511745088 520133696 := covers_join cert122 cert123

private theorem region520133696_528522304 : Covers 520133696 528522304 := covers_join cert124 cert125

private theorem region511745088_528522304 : Covers 511745088 528522304 := covers_join region511745088_520133696 region520133696_528522304

private theorem region499162176_528522304 : Covers 499162176 528522304 := covers_join region499162176_511745088 region511745088_528522304

private theorem region528522304_536910912 : Covers 528522304 536910912 := covers_join cert126 cert127

private theorem region536910912_545299520 : Covers 536910912 545299520 := covers_join cert128 cert129

private theorem region528522304_545299520 : Covers 528522304 545299520 := covers_join region528522304_536910912 region536910912_545299520

private theorem region545299520_553688128 : Covers 545299520 553688128 := covers_join cert130 cert131

private theorem region553688128_562076736 : Covers 553688128 562076736 := covers_join cert132 cert133

private theorem region545299520_562076736 : Covers 545299520 562076736 := covers_join region545299520_553688128 region553688128_562076736

private theorem region528522304_562076736 : Covers 528522304 562076736 := covers_join region528522304_545299520 region545299520_562076736

private theorem region499162176_562076736 : Covers 499162176 562076736 := covers_join region499162176_528522304 region528522304_562076736

private theorem region566271040_574659648 : Covers 566271040 574659648 := covers_join cert135 cert136

private theorem region562076736_574659648 : Covers 562076736 574659648 := covers_join cert134 region566271040_574659648

private theorem region574659648_583048256 : Covers 574659648 583048256 := covers_join cert137 cert138

private theorem region583048256_591436864 : Covers 583048256 591436864 := covers_join cert139 cert140

private theorem region574659648_591436864 : Covers 574659648 591436864 := covers_join region574659648_583048256 region583048256_591436864

private theorem region562076736_591436864 : Covers 562076736 591436864 := covers_join region562076736_574659648 region574659648_591436864

private theorem region591436864_599825472 : Covers 591436864 599825472 := covers_join cert141 cert142

private theorem region599825472_608214080 : Covers 599825472 608214080 := covers_join cert143 cert144

private theorem region591436864_608214080 : Covers 591436864 608214080 := covers_join region591436864_599825472 region599825472_608214080

private theorem region608214080_616602688 : Covers 608214080 616602688 := covers_join cert145 cert146

private theorem region616602688_624991296 : Covers 616602688 624991296 := covers_join cert147 cert148

private theorem region608214080_624991296 : Covers 608214080 624991296 := covers_join region608214080_616602688 region616602688_624991296

private theorem region591436864_624991296 : Covers 591436864 624991296 := covers_join region591436864_608214080 region608214080_624991296

private theorem region562076736_624991296 : Covers 562076736 624991296 := covers_join region562076736_591436864 region591436864_624991296

private theorem region499162176_624991296 : Covers 499162176 624991296 := covers_join region499162176_562076736 region562076736_624991296

private theorem region629185600_637574208 : Covers 629185600 637574208 := covers_join cert150 cert151

private theorem region624991296_637574208 : Covers 624991296 637574208 := covers_join cert149 region629185600_637574208

private theorem region637574208_645962816 : Covers 637574208 645962816 := covers_join cert152 cert153

private theorem region645962816_654351424 : Covers 645962816 654351424 := covers_join cert154 cert155

private theorem region637574208_654351424 : Covers 637574208 654351424 := covers_join region637574208_645962816 region645962816_654351424

private theorem region624991296_654351424 : Covers 624991296 654351424 := covers_join region624991296_637574208 region637574208_654351424

private theorem region654351424_662740032 : Covers 654351424 662740032 := covers_join cert156 cert157

private theorem region662740032_671128640 : Covers 662740032 671128640 := covers_join cert158 cert159

private theorem region654351424_671128640 : Covers 654351424 671128640 := covers_join region654351424_662740032 region662740032_671128640

private theorem region671128640_679517248 : Covers 671128640 679517248 := covers_join cert160 cert161

private theorem region679517248_687905856 : Covers 679517248 687905856 := covers_join cert162 cert163

private theorem region671128640_687905856 : Covers 671128640 687905856 := covers_join region671128640_679517248 region679517248_687905856

private theorem region654351424_687905856 : Covers 654351424 687905856 := covers_join region654351424_671128640 region671128640_687905856

private theorem region624991296_687905856 : Covers 624991296 687905856 := covers_join region624991296_654351424 region654351424_687905856

private theorem region692100160_700488768 : Covers 692100160 700488768 := covers_join cert165 cert166

private theorem region687905856_700488768 : Covers 687905856 700488768 := covers_join cert164 region692100160_700488768

private theorem region700488768_708877376 : Covers 700488768 708877376 := covers_join cert167 cert168

private theorem region708877376_717265984 : Covers 708877376 717265984 := covers_join cert169 cert170

private theorem region700488768_717265984 : Covers 700488768 717265984 := covers_join region700488768_708877376 region708877376_717265984

private theorem region687905856_717265984 : Covers 687905856 717265984 := covers_join region687905856_700488768 region700488768_717265984

private theorem region717265984_725654592 : Covers 717265984 725654592 := covers_join cert171 cert172

private theorem region725654592_734043200 : Covers 725654592 734043200 := covers_join cert173 cert174

private theorem region717265984_734043200 : Covers 717265984 734043200 := covers_join region717265984_725654592 region725654592_734043200

private theorem region734043200_742431808 : Covers 734043200 742431808 := covers_join cert175 cert176

private theorem region742431808_750820416 : Covers 742431808 750820416 := covers_join cert177 cert178

private theorem region734043200_750820416 : Covers 734043200 750820416 := covers_join region734043200_742431808 region742431808_750820416

private theorem region717265984_750820416 : Covers 717265984 750820416 := covers_join region717265984_734043200 region734043200_750820416

private theorem region687905856_750820416 : Covers 687905856 750820416 := covers_join region687905856_717265984 region717265984_750820416

private theorem region624991296_750820416 : Covers 624991296 750820416 := covers_join region624991296_687905856 region687905856_750820416

private theorem region499162176_750820416 : Covers 499162176 750820416 := covers_join region499162176_624991296 region624991296_750820416

private theorem region755014720_763403328 : Covers 755014720 763403328 := covers_join cert180 cert181

private theorem region750820416_763403328 : Covers 750820416 763403328 := covers_join cert179 region755014720_763403328

private theorem region763403328_771791936 : Covers 763403328 771791936 := covers_join cert182 cert183

private theorem region771791936_780180544 : Covers 771791936 780180544 := covers_join cert184 cert185

private theorem region763403328_780180544 : Covers 763403328 780180544 := covers_join region763403328_771791936 region771791936_780180544

private theorem region750820416_780180544 : Covers 750820416 780180544 := covers_join region750820416_763403328 region763403328_780180544

private theorem region780180544_788569152 : Covers 780180544 788569152 := covers_join cert186 cert187

private theorem region788569152_796957760 : Covers 788569152 796957760 := covers_join cert188 cert189

private theorem region780180544_796957760 : Covers 780180544 796957760 := covers_join region780180544_788569152 region788569152_796957760

private theorem region796957760_805346368 : Covers 796957760 805346368 := covers_join cert190 cert191

private theorem region805346368_813734976 : Covers 805346368 813734976 := covers_join cert192 cert193

private theorem region796957760_813734976 : Covers 796957760 813734976 := covers_join region796957760_805346368 region805346368_813734976

private theorem region780180544_813734976 : Covers 780180544 813734976 := covers_join region780180544_796957760 region796957760_813734976

private theorem region750820416_813734976 : Covers 750820416 813734976 := covers_join region750820416_780180544 region780180544_813734976

private theorem region817929280_826317888 : Covers 817929280 826317888 := covers_join cert195 cert196

private theorem region813734976_826317888 : Covers 813734976 826317888 := covers_join cert194 region817929280_826317888

private theorem region826317888_834706496 : Covers 826317888 834706496 := covers_join cert197 cert198

private theorem region834706496_843095104 : Covers 834706496 843095104 := covers_join cert199 cert200

private theorem region826317888_843095104 : Covers 826317888 843095104 := covers_join region826317888_834706496 region834706496_843095104

private theorem region813734976_843095104 : Covers 813734976 843095104 := covers_join region813734976_826317888 region826317888_843095104

private theorem region843095104_851483712 : Covers 843095104 851483712 := covers_join cert201 cert202

private theorem region851483712_859872320 : Covers 851483712 859872320 := covers_join cert203 cert204

private theorem region843095104_859872320 : Covers 843095104 859872320 := covers_join region843095104_851483712 region851483712_859872320

private theorem region859872320_868260928 : Covers 859872320 868260928 := covers_join cert205 cert206

private theorem region868260928_876649536 : Covers 868260928 876649536 := covers_join cert207 cert208

private theorem region859872320_876649536 : Covers 859872320 876649536 := covers_join region859872320_868260928 region868260928_876649536

private theorem region843095104_876649536 : Covers 843095104 876649536 := covers_join region843095104_859872320 region859872320_876649536

private theorem region813734976_876649536 : Covers 813734976 876649536 := covers_join region813734976_843095104 region843095104_876649536

private theorem region750820416_876649536 : Covers 750820416 876649536 := covers_join region750820416_813734976 region813734976_876649536

private theorem region880843840_889232448 : Covers 880843840 889232448 := covers_join cert210 cert211

private theorem region876649536_889232448 : Covers 876649536 889232448 := covers_join cert209 region880843840_889232448

private theorem region889232448_897621056 : Covers 889232448 897621056 := covers_join cert212 cert213

private theorem region897621056_906009664 : Covers 897621056 906009664 := covers_join cert214 cert215

private theorem region889232448_906009664 : Covers 889232448 906009664 := covers_join region889232448_897621056 region897621056_906009664

private theorem region876649536_906009664 : Covers 876649536 906009664 := covers_join region876649536_889232448 region889232448_906009664

private theorem region906009664_914398272 : Covers 906009664 914398272 := covers_join cert216 cert217

private theorem region914398272_922786880 : Covers 914398272 922786880 := covers_join cert218 cert219

private theorem region906009664_922786880 : Covers 906009664 922786880 := covers_join region906009664_914398272 region914398272_922786880

private theorem region922786880_931175488 : Covers 922786880 931175488 := covers_join cert220 cert221

private theorem region931175488_939564096 : Covers 931175488 939564096 := covers_join cert222 cert223

private theorem region922786880_939564096 : Covers 922786880 939564096 := covers_join region922786880_931175488 region931175488_939564096

private theorem region906009664_939564096 : Covers 906009664 939564096 := covers_join region906009664_922786880 region922786880_939564096

private theorem region876649536_939564096 : Covers 876649536 939564096 := covers_join region876649536_906009664 region906009664_939564096

private theorem region943758400_952147008 : Covers 943758400 952147008 := covers_join cert225 cert226

private theorem region939564096_952147008 : Covers 939564096 952147008 := covers_join cert224 region943758400_952147008

private theorem region952147008_960535616 : Covers 952147008 960535616 := covers_join cert227 cert228

private theorem region960535616_968924224 : Covers 960535616 968924224 := covers_join cert229 cert230

private theorem region952147008_968924224 : Covers 952147008 968924224 := covers_join region952147008_960535616 region960535616_968924224

private theorem region939564096_968924224 : Covers 939564096 968924224 := covers_join region939564096_952147008 region952147008_968924224

private theorem region968924224_977312832 : Covers 968924224 977312832 := covers_join cert231 cert232

private theorem region977312832_985701440 : Covers 977312832 985701440 := covers_join cert233 cert234

private theorem region968924224_985701440 : Covers 968924224 985701440 := covers_join region968924224_977312832 region977312832_985701440

private theorem region985701440_994090048 : Covers 985701440 994090048 := covers_join cert235 cert236

private theorem region994090048_1000119360 : Covers 994090048 1000119360 := covers_join cert237 cert238

private theorem region985701440_1000119360 : Covers 985701440 1000119360 := covers_join region985701440_994090048 region994090048_1000119360

private theorem region968924224_1000119360 : Covers 968924224 1000119360 := covers_join region968924224_985701440 region985701440_1000119360

private theorem region939564096_1000119360 : Covers 939564096 1000119360 := covers_join region939564096_968924224 region968924224_1000119360

private theorem region876649536_1000119360 : Covers 876649536 1000119360 := covers_join region876649536_939564096 region939564096_1000119360

private theorem region750820416_1000119360 : Covers 750820416 1000119360 := covers_join region750820416_876649536 region876649536_1000119360

private theorem region499162176_1000119360 : Covers 499162176 1000119360 := covers_join region499162176_750820416 region750820416_1000119360

private theorem region40000_1000119360 : Covers 40000 1000119360 := covers_join region40000_499162176 region499162176_1000119360

end EightDigits

theorem OMA.solution : OMA.R_oeis_a131614_R1.H1 := by
  intro k lo hi
  exact EightDigits.region40000_1000119360 k lo (by omega)
