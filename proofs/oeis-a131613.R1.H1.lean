import OMAReductions.R_oeis_a131613_R1

-- Credit: @TerryFYL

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

A valid digit is 9 exactly when its lowest and highest bits are both set. A carry
into a reserved guard bit records the existence of such a digit within each lane.
The precision in each lane is an optimization parameter. Both the binary arithmetic
and the coverage of every exponent in the stated interval are checked by the kernel.
The final digit-position implication is adapted from the merged parent reduction.
-/


namespace NineDigits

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

end NineDigits

namespace NineDigits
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
end NineDigits

namespace NineDigits

def hits (u x : ℕ) := (x &&& (x>>>3)) &&& u
def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=9 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb:b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=9 then 1 else 0 := by
  let x:=16*A+b
  have x4 : x>>>4=A := by rw [Nat.shiftRight_eq_div_pow];dsimp [x];omega
  have x3 : x>>>3=2*A+b/8 := by rw [Nat.shiftRight_eq_div_pow];dsimp [x];omega
  have mid : (x>>>3)>>>4=A>>>3 := by
    rw [←x4,←Nat.shiftRight_add,←Nat.shiftRight_add]
  have lo : (x &&& (x>>>3)) % 2 = if b=9 then 1 else 0 := by
    change (x &&& (x>>>3)) % 2^1 = _
    rw [Nat.and_mod_two_pow,x3]
    have s : x%2=b%2 := by dsimp [x];omega
    have t : (2*A+b/8)%2=b/8 := by omega
    change x%2 &&& ((2*A+b/8)%2) = _
    rw [s,t]
    interval_cases b <;> decide
  change (x &&& (x>>>3)) &&& (16*u+1) = _
  rw [split_and,Nat.shiftRight_and_distrib,x4,mid,lo]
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
    ∃ j<d, a/10^j%10=9 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=9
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
    ∀ a ∈ xs, ∃ j<d, a/10^j%10=9 := by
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

end NineDigits

namespace NineDigits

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
    ((((x &&& (x>>>3) &&& u) + mask) &&& guard) == guard) &&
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

end NineDigits

namespace NineDigits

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
end NineDigits

namespace NineDigits

theorem plusFast_eq (d n a b : ℕ) : plusFast (sizeU d n) (keep d n) a b=addPack d n a b := by
  simp only [plusFast,forceN_eq,addPack,raw,flags,Nat.add_zero]

theorem sweep_sound (d t : ℕ) (xs : List ℕ)
    (pass : sweep (sizeU d xs.length) (keep d xs.length) (guards d xs.length) t (pack d xs)=true) :
    ∀ l<t, ∀ a ∈ xs, ∃ j<d, (3^l*a)/10^j%10=9 := by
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
    ∃ j < 3*groups, (3^k)/10^j%10=9 := by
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

end NineDigits

namespace NineDigits

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=9 := by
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

end NineDigits

namespace NineDigits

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

end NineDigits

namespace NineDigits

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
end NineDigits

namespace NineDigits

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=9 := by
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
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (3^l*p.2)/10^j%10=9 := by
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
    ∃ j, (3^k)/10^j%10=9 := by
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

end NineDigits

namespace NineDigits

def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x =>
    ((((x &&& (x>>>3) &&& u)+mask) &&& guard) == guard) &&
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

end NineDigits

namespace NineDigits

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

end NineDigits

namespace NineDigits

theorem vsweep9_sound (t : ℕ) (xs : Lanes)
    (pass : sweep9 (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=9 := by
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
    ∃ j, (3^k)/10^j%10=9 := by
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
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=9 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

end NineDigits

namespace NineDigits
private lemma nd (j : ℕ) : ∀ x : ℕ, 9 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 9 := by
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
  ∀ k : ℕ, lo ≤ k → k < hi → 9 ∈ Nat.digits 10 (3^k)

theorem covers_nine (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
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

private def prec0 : ℕ := 0x3433532343334433434342533433342432226244655453335354334574634423234432343533232443343225243334433483353533432456642234433434333333443323434434533435535243224232333344443423433432352323444344445425437333342333354273553635334344344533454333253433354343334343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass0 : vtest9 40000 256 8192 prec0=true := by decide +kernel
private theorem cert0 : Covers 40000 4234304 :=
  covers_nine 40000 256 8192 prec0 (by decide) (by decide) pass0

private def prec1 : ℕ := 0x2245334434434543333533334434346335555345422443523533253243344333444342534345553444352233354444243433334543243343235645334424243523545332323523334443432453443444333453444353423345523332344254633675333533623354435333334533243454243432433344474442635443232444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass1 : vtest9 4234304 256 8192 prec1=true := by decide +kernel
private theorem cert1 : Covers 4234304 8428608 :=
  covers_nine 4234304 256 8192 prec1 (by decide) (by decide) pass1

private def prec2 : ℕ := 0x4333444533447354343443454344333234333443243434374433434342323553443443333465444344333453434353435244622333332644435533466435534444443346534443337433353437354334354347352233326373342733343334535434443443533433253342335743345334633444433333353636434353332453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass2 : vtest9 8428608 256 8192 prec2=true := by decide +kernel
private theorem cert2 : Covers 8428608 12622912 :=
  covers_nine 8428608 256 8192 prec2 (by decide) (by decide) pass2

private def prec3 : ℕ := 0x5233332462355444442634336664754343225434345343334345342435364444434333433244344433334534344425333323434442443245343544233443343237325344435343543434333334368245233352444236655442433434333843363343253332444332333353334335433533533344343353332433543335334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass3 : vtest9 12622912 256 8192 prec3=true := by decide +kernel
private theorem cert3 : Covers 12622912 16817216 :=
  covers_nine 12622912 256 8192 prec3 (by decide) (by decide) pass3

private def prec4 : ℕ := 0x3362355325243373334434433433242853432254433623433423653332243336434542333333333443343534434346534333334332365453343443325733342535333434325443325637342334345346342436333325233343324343333322427235434344443435326446353444443334343533435432533344335333333444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass4 : vtest9 16817216 256 8192 prec4=true := by decide +kernel
private theorem cert4 : Covers 16817216 21011520 :=
  covers_nine 16817216 256 8192 prec4 (by decide) (by decide) pass4

private def prec5 : ℕ := 0x2433443324442243235435434543633323433434532343334432533233333343532425252444364332332423434343344433433333334444435322454354423323234342333432242425334333424254333363234341445455622533465225333554432225427323343343342343333234532345643343343334343344353343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass5 : vtest9 21011520 256 8192 prec5=true := by decide +kernel
private theorem cert5 : Covers 21011520 25205824 :=
  covers_nine 21011520 256 8192 prec5 (by decide) (by decide) pass5

private def prec6 : ℕ := 0x3423424333435453455433253334223376434344234443534323353433236323374234342323323524545245357643533442443534423243543334344344434233573434523342324233435424467334344454632444433544543338437532423234335433434443334343463335254432633446363373645464334344554346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass6 : vtest9 25205824 256 8192 prec6=true := by decide +kernel
private theorem cert6 : Covers 25205824 29400128 :=
  covers_nine 25205824 256 8192 prec6 (by decide) (by decide) pass6

private def prec7 : ℕ := 0x5526433333336233433347434534233333433344435533435266233345333344223443343544343473673433445324355344335483434443343343444323232334434553333335335445345445365433345744423233456435374545333333254344333434334334343344324244334394345335344622553433445355553425
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass7 : vtest9 29400128 256 8192 prec7=true := by decide +kernel
private theorem cert7 : Covers 29400128 33594432 :=
  covers_nine 29400128 256 8192 prec7 (by decide) (by decide) pass7

private def prec8 : ℕ := 0x4323433453336337335394433462333534444233424343233443433323433342363343353333444635234433334345553343313324424448523545544343534635354335533327624353324435434435333323344433334234453444334344344453336334323343345333443334343334632333242644533334444434334435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass8 : vtest9 33594432 256 8192 prec8=true := by decide +kernel
private theorem cert8 : Covers 33594432 37788736 :=
  covers_nine 33594432 256 8192 prec8 (by decide) (by decide) pass8

private def prec9 : ℕ := 0x3344334433237323334343444633233323325244335452644233324442423434344353423844345453224342343274343454334437254334323334443344355333433243435363342333524335544367354353334633543443342244442336444322334445444343344343344536334333344444445373332232434554233442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass9 : vtest9 37788736 256 8192 prec9=true := by decide +kernel
private theorem cert9 : Covers 37788736 41983040 :=
  covers_nine 37788736 256 8192 prec9 (by decide) (by decide) pass9

private def prec10 : ℕ := 0x3423354544445324233526333233433343354233342444433623535423332334433446434535333332456444334533342234453633334625443332335443342332445333254432243235333433342345532344353544435324335443543573533443333333342344443343353463322423444433344233334223346334325244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass10 : vtest9 41983040 256 8192 prec10=true := by decide +kernel
private theorem cert10 : Covers 41983040 46177344 :=
  covers_nine 41983040 256 8192 prec10 (by decide) (by decide) pass10

private def prec11 : ℕ := 0x4354422454336334543634424336433533435443333333353644454342434336232423433434353344333553343434334434424232233444643543233534443335234434352434533242533824364563253244336433428233323423343533333424344434344322443433233244333643534454363334344567223434223433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass11 : vtest9 46177344 256 8192 prec11=true := by decide +kernel
private theorem cert11 : Covers 46177344 50371648 :=
  covers_nine 46177344 256 8192 prec11 (by decide) (by decide) pass11

private def prec12 : ℕ := 0x4433343444444333344434335443334333344334232434223632343474423323333346333234433255353234643545333434532342333563444353325645354424324324343354466332344432357635537534644444634332344343333433354436222355354364354343434343743244332425346363344335552533333232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass12 : vtest9 50371648 256 8192 prec12=true := by decide +kernel
private theorem cert12 : Covers 50371648 54565952 :=
  covers_nine 50371648 256 8192 prec12 (by decide) (by decide) pass12

private def prec13 : ℕ := 0x8363543c33344333334344336434434244243353333225235334435343374453323433324544354345434344333454534533333462233343436543232523344452254443563483233332343384533353325333454343333243643244424546333342334334334323332453444333425434433233333535342524633323363343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass13 : vtest9 54565952 256 8192 prec13=true := by decide +kernel
private theorem cert13 : Covers 54565952 58760256 :=
  covers_nine 54565952 256 8192 prec13 (by decide) (by decide) pass13

private def prec14 : ℕ := 0x3554355337546352432533435457442232432433445326623243233233343333347433435443342432243354452333322232534444334553464326323444335354223345433643443434744243335434644323322542434334435342354443334336342435336343434443442333533233327656354755334635344567354344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass14 : vtest9 58760256 256 8192 prec14=true := by decide +kernel
private theorem cert14 : Covers 58760256 62954560 :=
  covers_nine 58760256 256 8192 prec14 (by decide) (by decide) pass14

private def prec15 : ℕ := 0x3333333343353344223533334442334225236323452325242343424235254243534544355344544333424343645334323233443546333345434364333443534253435244434344353334663533433253543423383236446555342334346432334334335443343344333325454432642523433354464324442464242356425323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass15 : vtest9 62954560 256 8192 prec15=true := by decide +kernel
private theorem cert15 : Covers 62954560 67148864 :=
  covers_nine 62954560 256 8192 prec15 (by decide) (by decide) pass15

private def prec16 : ℕ := 0x3435323442426245334443343333233243333435252342335352332732333534563533434433733443333553433424233433333352443354332324444233564434343343553334344443323532433343333344343642458443333423424232433525342222644326342325453353425433223443443432335353534443454443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass16 : vtest9 67148864 256 8192 prec16=true := by decide +kernel
private theorem cert16 : Covers 67148864 71343168 :=
  covers_nine 67148864 256 8192 prec16 (by decide) (by decide) pass16

private def prec17 : ℕ := 0x3223423245422333436263332233333354353246243333333355243434455323353333634523244435374433333443353243454354534442523255523234443565333432533233333333433233333344533435234442473723343425343524434533363545335323333334343633433243432453433324434474353334568644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass17 : vtest9 71343168 256 8192 prec17=true := by decide +kernel
private theorem cert17 : Covers 71343168 75537472 :=
  covers_nine 71343168 256 8192 prec17 (by decide) (by decide) pass17

private def prec18 : ℕ := 0x6523224234344323433333335443632423355344456533535324532245543474343434432535432353445442333442633523472333333333333434333533334355335444343433333433434243342253445433344353435343824434534335434343452353253333346432342333434364334433323334443442233437464453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass18 : vtest9 75537472 256 8192 prec18=true := by decide +kernel
private theorem cert18 : Covers 75537472 79731776 :=
  covers_nine 75537472 256 8192 prec18 (by decide) (by decide) pass18

private def prec19 : ℕ := 0x3433333333344643433335442433564434233333337333424534334544232344323233423234334334433333344534233453326234334434543235234333332623356526242346234353343545343643434334433344345333353433344223233252454434432333655734432432223443294323533343443264334234323643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass19 : vtest9 79731776 256 8192 prec19=true := by decide +kernel
private theorem cert19 : Covers 79731776 83926080 :=
  covers_nine 79731776 256 8192 prec19 (by decide) (by decide) pass19

private def prec20 : ℕ := 0x5443332333332234543346332544233465333333323333352344433436554433334344333333353543433424535343435424335334344335455342333435235334234324443354333435465223333344332243434533444334545424343443343333433437425535343333453424473444453443534433424234342332433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass20 : vtest9 83926080 256 8192 prec20=true := by decide +kernel
private theorem cert20 : Covers 83926080 88120384 :=
  covers_nine 83926080 256 8192 prec20 (by decide) (by decide) pass20

private def prec21 : ℕ := 0x4532534443333342335332253443434434335436433364334323235356334433534536322323343343534323336343373333335435434344435245333433333343344523434334433353534334354663542443464344453634234534334242353425334334426344433433343234543444433224444442233435544563233364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass21 : vtest9 88120384 256 8192 prec21=true := by decide +kernel
private theorem cert21 : Covers 88120384 92314688 :=
  covers_nine 88120384 256 8192 prec21 (by decide) (by decide) pass21

private def prec22 : ℕ := 0x4434343332343633334323333234432323632242436344332343327534437333445334644436343234344544333325334226353524332333323343354443544442543533344335254242333343433444533434334334436332334544424353334354364434363543434442333434346544365433333253524432343433642454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22 : vtest9 92314688 256 8192 prec22=true := by decide +kernel
private theorem cert22 : Covers 92314688 96508992 :=
  covers_nine 92314688 256 8192 prec22 (by decide) (by decide) pass22

private def prec23 : ℕ := 0x5443344232225234556433333473323442355443343355343337233324542334334443343434445222322463434463443564352452243445344353333323325233443354424334443235242234323234332326332533234735434443433435225244234335335344433443433445334242324342442333534443342254354432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23 : vtest9 96508992 256 8192 prec23=true := by decide +kernel
private theorem cert23 : Covers 96508992 100703296 :=
  covers_nine 96508992 256 8192 prec23 (by decide) (by decide) pass23

private def prec24 : ℕ := 0x3443364434433333386733343453443433424234223443544345444623442443424443534444246526443434346334334234442633352323633334344224454233452533343634444334343353434638562433338643363333444342543433343323352454443354325354324333343434323523244443363343363345464335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24 : vtest9 100703296 256 8192 prec24=true := by decide +kernel
private theorem cert24 : Covers 100703296 104897600 :=
  covers_nine 100703296 256 8192 prec24 (by decide) (by decide) pass24

private def prec25 : ℕ := 0x5333335334543334325744246334545432343533545533434224454736235535334324324433325264524432234344433323322254333333463424334335534353633333234424433374353333232434553263434443433523344443343333343533234333343423324323333432342344333424323456323254533334335434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25 : vtest9 104897600 256 8192 prec25=true := by decide +kernel
private theorem cert25 : Covers 104897600 109091904 :=
  covers_nine 104897600 256 8192 prec25 (by decide) (by decide) pass25

private def prec26 : ℕ := 0x3334333423344444334544272342333444323435333453664343543355543252433444224634324523343433534333433462243433254433534634423763233544343233434255433343343533532362323334334644753354336333533234333433346443343337333323525334333333434352443334234433434335344233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26 : vtest9 109091904 256 8192 prec26=true := by decide +kernel
private theorem cert26 : Covers 109091904 113286208 :=
  covers_nine 109091904 256 8192 prec26 (by decide) (by decide) pass26

private def prec27 : ℕ := 0x4332332423434463544425443333542334233443253434333446336333463544342433442772365525253647224445253345343342433564333434645332444445236542332444643346225343425453544456336334425434443344333455336443343423644334446553433337355344434423443444443433333544332544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27 : vtest9 113286208 256 8192 prec27=true := by decide +kernel
private theorem cert27 : Covers 113286208 117480512 :=
  covers_nine 113286208 256 8192 prec27 (by decide) (by decide) pass27

private def prec28 : ℕ := 0x4334442334643333453633342353453324344333543437443433253444333432322534445355444324443353734353833323433434433235633343344346334423325344446343335332434324343433225333334437542349333234324243554233434445554334544353436222523634433645345335444243243343534353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28 : vtest9 117480512 256 8192 prec28=true := by decide +kernel
private theorem cert28 : Covers 117480512 121674816 :=
  covers_nine 117480512 256 8192 prec28 (by decide) (by decide) pass28

private def prec29 : ℕ := 0x3385364535334554435352443642333334243343423434622336434564432434423333643223333334323243334423444242534353333333432244344363343324464433423323533255444233453243345323234363542734342334323345443552644333646433533546343444233333253444366543254433234333334445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29 : vtest9 121674816 256 8192 prec29=true := by decide +kernel
private theorem cert29 : Covers 121674816 125869120 :=
  covers_nine 121674816 256 8192 prec29 (by decide) (by decide) pass29

private def prec30 : ℕ := 0x3453444334535243434552442423334333434444434564544344454842334432634333233244245423333423434443347646334343343733423343644444243534534242353353534433224236242222443343343334534533443442333335354343454335444334453356533433353353433344443353544444333443342433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30 : vtest9 125869120 256 8192 prec30=true := by decide +kernel
private theorem cert30 : Covers 125869120 130063424 :=
  covers_nine 125869120 256 8192 prec30 (by decide) (by decide) pass30

private def prec31 : ℕ := 0x1455325633334634333443537454454434243333333445323833332234343244443243442344454344323432234675224243344263338443434232334734333322445447624334544434333434334453234335444535344233342524237233432342643344443346325554453332443334345333342633334543343534254353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31 : vtest9 130063424 256 8192 prec31=true := by decide +kernel
private theorem cert31 : Covers 130063424 134257728 :=
  covers_nine 130063424 256 8192 prec31 (by decide) (by decide) pass31

private def prec32 : ℕ := 0x3435444443574323523332544443564323232725254435323363534545435334324354233334344434243433644333344335324633323342253333453424353436543543343437333435434333448434465334343434333343433246343453355443344332324333345442444333353345444434453435324434322344343444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32 : vtest9 134257728 256 8192 prec32=true := by decide +kernel
private theorem cert32 : Covers 134257728 138452032 :=
  covers_nine 134257728 256 8192 prec32 (by decide) (by decide) pass32

private def prec33 : ℕ := 0x4354334632353243343332243343224452433433625354473443644533434436444364253532334454633334434323333434434435232333343443343334533425326323535553434432453332344433752332443333466424634423322444345343333323545354342534433324523433335435243433335342233433543342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33 : vtest9 138452032 256 8192 prec33=true := by decide +kernel
private theorem cert33 : Covers 138452032 142646336 :=
  covers_nine 138452032 256 8192 prec33 (by decide) (by decide) pass33

private def prec34 : ℕ := 0x3774345333354433343524353432525533524333432544533433442524533353434223345344653443534344334444344342325433354454533344443352633432435333633432234445344344535344634433437534343343532443335432223442333333443334253444243333533455327523324335334263345533432263
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34 : vtest9 142646336 256 8192 prec34=true := by decide +kernel
private theorem cert34 : Covers 142646336 146840640 :=
  covers_nine 142646336 256 8192 prec34 (by decide) (by decide) pass34

private def prec35 : ℕ := 0x532353244453435432332533243433353254345334374453a432353336434544333435332334544454625443334235343463333353443433344462244345434334434345356365554353233323233236332454334744435345443523534242433376674334335323353844246453345363232354433343333435353445553533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35 : vtest9 146840640 256 8192 prec35=true := by decide +kernel
private theorem cert35 : Covers 146840640 151034944 :=
  covers_nine 146840640 256 8192 prec35 (by decide) (by decide) pass35

private def prec36 : ℕ := 0x3553443434345343334232343336432532333354564424353333433543444344332446433233426435332534224432647333445335333292224344224236344445423435444432454542532333633732343433333324334353344533334234345333446433343453342233333433323335344465343343332433333323442343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36 : vtest9 151034944 256 8192 prec36=true := by decide +kernel
private theorem cert36 : Covers 151034944 155229248 :=
  covers_nine 151034944 256 8192 prec36 (by decide) (by decide) pass36

private def prec37 : ℕ := 0x3435865644533553233544444454336335643422424434234463453343342332343436333234343234544243453444243325343343444534454443242522333344445632443334343423234343333434433244443433383725443453445553463443363344233336346534343343264343762352253734336233443653334332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37 : vtest9 155229248 256 8192 prec37=true := by decide +kernel
private theorem cert37 : Covers 155229248 159423552 :=
  covers_nine 155229248 256 8192 prec37 (by decide) (by decide) pass37

private def prec38 : ℕ := 0x4423423553434444663435434323434333434344446333334434343353334333342544344443334254343553434343334432434333352232484433333443264254424736333324325534374334333233443434233223343434353343335553433543335265463442234543433334435377444443423433423542633234234233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38 : vtest9 159423552 256 8192 prec38=true := by decide +kernel
private theorem cert38 : Covers 159423552 163617856 :=
  covers_nine 159423552 256 8192 prec38 (by decide) (by decide) pass38

private def prec39 : ℕ := 0x5444343453225274442544244342344333333332443343336544335445432434432244436234254323442234444634333535233445345355332335343253343245323333545335633433342523434344444443322434344344244443434444442344434453334432333335445324343344392342433453334343234344775332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39 : vtest9 163617856 256 8192 prec39=true := by decide +kernel
private theorem cert39 : Covers 163617856 167812160 :=
  covers_nine 163617856 256 8192 prec39 (by decide) (by decide) pass39

private def prec40 : ℕ := 0x4353444333422423234344534544334554535532335333334245444343424545445445643334334343243444532463534343554233444233334346336533464437223454532333433424357453635243324845435353435533336344333473344433424254344353734343234543633533334432433234334433443446236354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40 : vtest9 167812160 256 8192 prec40=true := by decide +kernel
private theorem cert40 : Covers 167812160 172006464 :=
  covers_nine 167812160 256 8192 prec40 (by decide) (by decide) pass40

private def prec41 : ℕ := 0x3252934434535353434323353224332333323355423434333344334424423332423333633332422453333333453242535334333243346443433743324442244333355354233453643345333442243353643245234243453334443343354433456354434436533424433434443456435234433253323433346565633333635536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41 : vtest9 172006464 256 8192 prec41=true := by decide +kernel
private theorem cert41 : Covers 172006464 176200768 :=
  covers_nine 172006464 256 8192 prec41 (by decide) (by decide) pass41

private def prec42 : ℕ := 0x2442342243333234335235333333334338444432554424423434332434432334733534334365345432433334533527334334353364373364244322353432424245354344333434434453235666645443344365342533233233334354537453655346324343342435434333433334232333333334334433433533333443323333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42 : vtest9 176200768 256 8192 prec42=true := by decide +kernel
private theorem cert42 : Covers 176200768 180395072 :=
  covers_nine 176200768 256 8192 prec42 (by decide) (by decide) pass42

private def prec43 : ℕ := 0x3233546333544533633444354433453342453344355453445453334584535554446433233433344443323354643754343455524465553533354335332433622344234334343437363333453526342322345632745444334435534544434334244433342334345445325333333454443324343363334234435445332432325633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43 : vtest9 180395072 256 8192 prec43=true := by decide +kernel
private theorem cert43 : Covers 180395072 184589376 :=
  covers_nine 180395072 256 8192 prec43 (by decide) (by decide) pass43

private def prec44 : ℕ := 0x4545346523554445344255447322334434332363333633443532434524363345243443734323333373236433333333443343354364334355575433343443334424333423333454343244243347233544423434524543435646533343434323434434565333363343335433334353453325323233343335333534353353433534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44 : vtest9 184589376 256 8192 prec44=true := by decide +kernel
private theorem cert44 : Covers 184589376 188783680 :=
  covers_nine 184589376 256 8192 prec44 (by decide) (by decide) pass44

private def prec45 : ℕ := 0x4524433342424452524444434332534232333253342363444333333342234355452354272253334336333443333344343444344334325343323334433334623343443653334333444343445333332244445333432452323533422355534343334334234333333343434235342426256233533533423333422335425334434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45 : vtest9 188783680 256 8192 prec45=true := by decide +kernel
private theorem cert45 : Covers 188783680 192977984 :=
  covers_nine 188783680 256 8192 prec45 (by decide) (by decide) pass45

private def prec46 : ℕ := 0x3535465234324524552542442462333533333345433453344546345243222452322343344233253455334223434643534334353332323363334343345234234464244232534444343543335543333224536632333344235354432343333452423633335343343324434354a43672243543244843653433332225233443333345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46 : vtest9 192977984 256 8192 prec46=true := by decide +kernel
private theorem cert46 : Covers 192977984 197172288 :=
  covers_nine 192977984 256 8192 prec46 (by decide) (by decide) pass46

private def prec47 : ℕ := 0x2543334543443744334343323434335332334333323435645353422443334356244344435323223742643443335322354244323343323524335232445355332434432333346343424343343243455343542373632442245333434437323232434324334353433343642333443433534325462343233343453334443353435233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47 : vtest9 197172288 256 8192 prec47=true := by decide +kernel
private theorem cert47 : Covers 197172288 201366592 :=
  covers_nine 197172288 256 8192 prec47 (by decide) (by decide) pass47

private def prec48 : ℕ := 0x4323844443352444443334345245344244334445434438243455333433443354333453333443524244644543232347433753345454444434522344454333225633426463425335553322333434444233352333647332322433233383353424524333223334342333374352346354433523434445244345554324443464534523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48 : vtest9 201366592 256 8192 prec48=true := by decide +kernel
private theorem cert48 : Covers 201366592 205560896 :=
  covers_nine 201366592 256 8192 prec48 (by decide) (by decide) pass48

private def prec49 : ℕ := 0x4344855355334333323433324324434332342434334243524323332432432333328543532323333552443443634343323443354438363332343333553234325342335542443353646254344435444634352253457323334236443433554434355333533344337333254333464223432563334433333435422343346533323344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49 : vtest9 205560896 256 8192 prec49=true := by decide +kernel
private theorem cert49 : Covers 205560896 209755200 :=
  covers_nine 205560896 256 8192 prec49 (by decide) (by decide) pass49

private def prec50 : ℕ := 0x5444433344243344394233533534334444335246353343235333334334354333323434244434622426432343343435344444342543434534434356334324442433334753325424444333434334344444334325333425332444353642453446434433334834334544343335324343543443563333545442453542434445324354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50 : vtest9 209755200 256 8192 prec50=true := by decide +kernel
private theorem cert50 : Covers 209755200 213949504 :=
  covers_nine 209755200 256 8192 prec50 (by decide) (by decide) pass50

private def prec51 : ℕ := 0x5333254524553433433233433333334344466543733233324544443345334324325343274434633433543523442554244444243434344433344345334233333734324443333424543334243433343244223332432242484434343425432353343432354352244334444244334344233442353342333424455533332334234434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51 : vtest9 213949504 256 8192 prec51=true := by decide +kernel
private theorem cert51 : Covers 213949504 218143808 :=
  covers_nine 213949504 256 8192 prec51 (by decide) (by decide) pass51

private def prec52 : ℕ := 0x3343433444453454423333633344524443248324334632333434573523655353473233564635435383345534b24432964444253324432343434332344453523234524463342243344444353433324335333344453534325433424543444333345434423332333444334543326444442344365363332454323325343343443344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52 : vtest9 218143808 256 8192 prec52=true := by decide +kernel
private theorem cert52 : Covers 218143808 222338112 :=
  covers_nine 218143808 256 8192 prec52 (by decide) (by decide) pass52

private def prec53 : ℕ := 0x44343432364533454342383654443533334744236a3332654264334344273744634353344222323633844632333334337343334433435323524344332523324234333245334663533423233343474244432353235355433337342343353533324243334343343433534324632462434333333534434343334535344343424434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53 : vtest9 222338112 256 8192 prec53=true := by decide +kernel
private theorem cert53 : Covers 222338112 226532416 :=
  covers_nine 222338112 256 8192 prec53 (by decide) (by decide) pass53

private def prec54 : ℕ := 0x4333334462435453323345334343334443436432333343633333243434333333545546245225444533343432544445454443444345322335446435343464534434643434433434452422634444353654638374345333333444432223355422344244343243444534334433433233343343435544344443343465543353333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54 : vtest9 226532416 256 8192 prec54=true := by decide +kernel
private theorem cert54 : Covers 226532416 230726720 :=
  covers_nine 226532416 256 8192 prec54 (by decide) (by decide) pass54

private def prec55 : ℕ := 0x3534643643533434345227335335422553434333343346324433442363353335437425333343333434423633562343443473543434823532325233335444343232254436344466443433335352434354443633334324353343444543332323354544332443444433235323436324432335434344334333424244345333433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55 : vtest9 230726720 256 8192 prec55=true := by decide +kernel
private theorem cert55 : Covers 230726720 234921024 :=
  covers_nine 230726720 256 8192 prec55 (by decide) (by decide) pass55

private def prec56 : ℕ := 0x4223243334433543234563343323254373385424524337433343232593233434246344233434344433345333522453433445644423244533284244433335353535365343333542254243353333353443433546335334234335545442342344436543343443343453453334324426524443343329333654335334324353524344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56 : vtest9 234921024 256 8192 prec56=true := by decide +kernel
private theorem cert56 : Covers 234921024 239115328 :=
  covers_nine 234921024 256 8192 prec56 (by decide) (by decide) pass56

private def prec57 : ℕ := 0x3333363333233344534342243544436324333343444434363234335544565443342323443324324344335645435432353453332236242424334543434454232233433425544324445383543373384244454434343343233434332323344535243537334323534436433332253334343535334434264324526433335242343436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57 : vtest9 239115328 256 8192 prec57=true := by decide +kernel
private theorem cert57 : Covers 239115328 243309632 :=
  covers_nine 239115328 256 8192 prec57 (by decide) (by decide) pass57

private def prec58 : ℕ := 0x5443545544553344534444332343342436333244543333344453243544234343444333434224335324633354324333353333333343424534333343442335435343354436454352533343333433554323335332333326234333435434335444532343453333243553533543344253345334343343334534343354434423445342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58 : vtest9 243309632 256 8192 prec58=true := by decide +kernel
private theorem cert58 : Covers 243309632 247503936 :=
  covers_nine 243309632 256 8192 prec58 (by decide) (by decide) pass58

private def prec59 : ℕ := 0x42343542464433456427432234334344583434343243343343443333564455343444443424443533323453344224433536433323543333444434243363333324533325443523443425243524534323a2334339233334633333523343334433333644343454235443633534333243526342343343542344333433324334332532
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59 : vtest9 247503936 256 8192 prec59=true := by decide +kernel
private theorem cert59 : Covers 247503936 251698240 :=
  covers_nine 247503936 256 8192 prec59 (by decide) (by decide) pass59

private def prec60 : ℕ := 0x3435262845343333344333344354562346465333355554335333334434345233442643348433544254433443434934544253423353543364333224254433233554233233324224347532433543443333344443633343235325523444323533354734253442443323333352343333346433434444445533453234533333643434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60 : vtest9 251698240 256 8192 prec60=true := by decide +kernel
private theorem cert60 : Covers 251698240 255892544 :=
  covers_nine 251698240 256 8192 prec60 (by decide) (by decide) pass60

private def prec61 : ℕ := 0x5443433262234332234345333435345245344444524453373433444466433234333334423343444454332444434363333536323224234434443333345563234733445454243345333634443436524434534233333363234453394334433422343443444244334353443244444644444453544432343437335443563343253332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61 : vtest9 255892544 256 8192 prec61=true := by decide +kernel
private theorem cert61 : Covers 255892544 260086848 :=
  covers_nine 255892544 256 8192 prec61 (by decide) (by decide) pass61

private def prec62 : ℕ := 0x3222334343433273543334244433332323434343334432424532332353543434434443323332435664545342323454434463343634333433324432563343343545442444333324333346443423334433443233343343343244332363444543534553342243243636323443344452425334554433343333443533236733433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62 : vtest9 260086848 256 8192 prec62=true := by decide +kernel
private theorem cert62 : Covers 260086848 264281152 :=
  covers_nine 260086848 256 8192 prec62 (by decide) (by decide) pass62

private def prec63 : ℕ := 0x3443343342485323453443333333524433434435333334644343344435363633433334534343545664334445333233326222343422334433433244453544443342264523525443342264734433253345325334433445333343434233343233333443242536354423535333452344554324333445434343354243343444254453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63 : vtest9 264281152 256 8192 prec63=true := by decide +kernel
private theorem cert63 : Covers 264281152 268475456 :=
  covers_nine 264281152 256 8192 prec63 (by decide) (by decide) pass63

private def prec64 : ℕ := 0x2434234334434234247334342243532563533343433444452326343234434246435323322373332643333333375335425434433335433342444324326364243342343353334443344353363433423444333642434343354463333453323232336334233333233444383343535334244336243347454334223444344634255244
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64 : vtest9 268475456 256 8192 prec64=true := by decide +kernel
private theorem cert64 : Covers 268475456 272669760 :=
  covers_nine 268475456 256 8192 prec64 (by decide) (by decide) pass64

private def prec65 : ℕ := 0x3452422434343433362355433323353354423432452424342433333333253553336235433543535232443352644432433424444324533354334345543542344453633334452334446454345443345532243433533333747323253324333333335453334556234533426553454523334344333353534323448354424433325442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65 : vtest9 272669760 256 8192 prec65=true := by decide +kernel
private theorem cert65 : Covers 272669760 276864064 :=
  covers_nine 272669760 256 8192 prec65 (by decide) (by decide) pass65

private def prec66 : ℕ := 0x8344342245354333434254432335542534334342436364454424362352323364333334423434552243496453442435335334452453444333333455333443345342453344434254364335434353534435635334544443433544434633444334345432335342434425334345334334334354475422344445534534233333333844
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66 : vtest9 276864064 256 8192 prec66=true := by decide +kernel
private theorem cert66 : Covers 276864064 281058368 :=
  covers_nine 276864064 256 8192 prec66 (by decide) (by decide) pass66

private def prec67 : ℕ := 0x4333354333433443533443534434223425332332243342453524334464633444342336343342434342533733433235324322444245533444568434334535332348424443353443433335332343444334336335222333643535333334433345443353333445445324333335645333243482354263323443344543324334424343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67 : vtest9 281058368 256 8192 prec67=true := by decide +kernel
private theorem cert67 : Covers 281058368 285252672 :=
  covers_nine 281058368 256 8192 prec67 (by decide) (by decide) pass67

private def prec68 : ℕ := 0x5433345333333354233423335224434343334344833332433423443342534234232524323334324436432432756344343334433534344343444342444523743546334362333535344333444334244348432444752432333333343434354323654355634333232655334343353233633344346344543332335333365523334342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68 : vtest9 285252672 256 8192 prec68=true := by decide +kernel
private theorem cert68 : Covers 285252672 289446976 :=
  covers_nine 285252672 256 8192 prec68 (by decide) (by decide) pass68

private def prec69 : ℕ := 0x5434434253334263325425343333363442343452437245242426233352453433434334234635243432644443223433544345635443442533324342352245543334235353534233434343433335443333435355543433337423344334353233324333444434353233432635553533432434644433533243434434342434355434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69 : vtest9 289446976 256 8192 prec69=true := by decide +kernel
private theorem cert69 : Covers 289446976 293641280 :=
  covers_nine 289446976 256 8192 prec69 (by decide) (by decide) pass69

private def prec70 : ℕ := 0x4334442233522232433544644526433345333444444453363323445324363455224433523233344433434323463233344352444432334232255533433333464336343342433343354434445433433524443444422434334423433622336433434333653544533333534434442423345434443326334353476334433255455722
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70 : vtest9 293641280 256 8192 prec70=true := by decide +kernel
private theorem cert70 : Covers 293641280 297835584 :=
  covers_nine 293641280 256 8192 prec70 (by decide) (by decide) pass70

private def prec71 : ℕ := 0x4356454335354235335333754545453334433325433344454343333433433332333644345333434334434523534224242332523543243443336343425342235653444333353554385453443325324533223224433335345432334234335233583443345343346443334433424533236334444444433324233324433333432443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71 : vtest9 297835584 256 8192 prec71=true := by decide +kernel
private theorem cert71 : Covers 297835584 302029888 :=
  covers_nine 297835584 256 8192 prec71 (by decide) (by decide) pass71

private def prec72 : ℕ := 0x4333445343434343424423444443245354354245445344234332343333453433334442434343344344344322233523344374435475453433343342443434433443333333334434333335233332425444563344452545333343545325344344233433337323252332333343234442223344233233334333345332333223543433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72 : vtest9 302029888 256 8192 prec72=true := by decide +kernel
private theorem cert72 : Covers 302029888 306224192 :=
  covers_nine 302029888 256 8192 prec72 (by decide) (by decide) pass72

private def prec73 : ℕ := 0x3333345349433344224324453442533243544534333335253354334363335535433424333423243323354335333323333434343365334234433344333543534323463232364224343325453244633333353333344432533432333444233424663544434253443533433432333534334455444443543443332332435492445643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73 : vtest9 306224192 256 8192 prec73=true := by decide +kernel
private theorem cert73 : Covers 306224192 310418496 :=
  covers_nine 306224192 256 8192 prec73 (by decide) (by decide) pass73

private def prec74 : ℕ := 0x3544634344384433664324334463322345353443334333273363453233324533332443433243534454243423433332333322345334337245343353534333333352323452633533433242533435333724432334333343453334334434638434432343243345323333343434435454546545454633422343333535364324434243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74 : vtest9 310418496 256 8192 prec74=true := by decide +kernel
private theorem cert74 : Covers 310418496 314612800 :=
  covers_nine 310418496 256 8192 prec74 (by decide) (by decide) pass74

private def prec75 : ℕ := 0x3344634434334423332373442443343534433433634553575354335324343332632443422437454534333343335643533243433643554263356363343345344353333433443245343353323442435443343364233344425232334544322533533354335445324373356433334454343424433445342344334344433334334464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75 : vtest9 314612800 256 8192 prec75=true := by decide +kernel
private theorem cert75 : Covers 314612800 318807104 :=
  covers_nine 314612800 256 8192 prec75 (by decide) (by decide) pass75

private def prec76 : ℕ := 0x3434344334442243544332322434345364434243454344443243453324343333454523374334334433453333345434334353343234335544433454344435436474533443343533423433354322343443333343233433433422233324232343234435533536433423455333444533557432335434422233342323433352364454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76 : vtest9 318807104 256 8192 prec76=true := by decide +kernel
private theorem cert76 : Covers 318807104 323001408 :=
  covers_nine 318807104 256 8192 prec76 (by decide) (by decide) pass76

private def prec77 : ℕ := 0x3343453333434446323233332453433343526454456344422326352342333353434366342233543333434553433322334243243643432346335334334354533334264325343332334533544433426332333343534434333638553344222853443433246335432638244352442243433333334234533544344444437343375423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77 : vtest9 323001408 256 8192 prec77=true := by decide +kernel
private theorem cert77 : Covers 323001408 327195712 :=
  covers_nine 323001408 256 8192 prec77 (by decide) (by decide) pass77

private def prec78 : ℕ := 0x4334443445443343325333243342543335344343444333463625443633553425343333234233333333435333533454434333333235353322723334353334433334433532244334334533535443432443235334434544634453373333333243332533226353633543253433343324444253454244335334425363334333322344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78 : vtest9 327195712 256 8192 prec78=true := by decide +kernel
private theorem cert78 : Covers 327195712 331390016 :=
  covers_nine 327195712 256 8192 prec78 (by decide) (by decide) pass78

private def prec79 : ℕ := 0xb643345643452535335563333633343442435433443442334324635635335322434334434442334236465356334334344544346333243335363522433234654343444334324243343634233333264454223422343343337435332433433243343432443362443344342447335324242352344224633434434563234343742346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79 : vtest9 331390016 256 8192 prec79=true := by decide +kernel
private theorem cert79 : Covers 331390016 335584320 :=
  covers_nine 331390016 256 8192 prec79 (by decide) (by decide) pass79

private def prec80 : ℕ := 0x4433342444334322434363524422353463223343344332333343334342324434424432443433534524233534234343363443633343326554443542553353422445323453264332333233332333332433436322433435234433433433433433334433344442333475333335234354333534433434233424524244344633345443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80 : vtest9 335584320 256 8192 prec80=true := by decide +kernel
private theorem cert80 : Covers 335584320 339778624 :=
  covers_nine 335584320 256 8192 prec80 (by decide) (by decide) pass80

private def prec81 : ℕ := 0x4234453344233433333436342333333434336434554563243353334242346254333242333532433633542424333333343445453435253642433453434433334342334345443364444343327343235343444233546834255432546253233522333533544433332242433535345344435443343235333474334354554342445446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81 : vtest9 339778624 256 8192 prec81=true := by decide +kernel
private theorem cert81 : Covers 339778624 343972928 :=
  covers_nine 339778624 256 8192 prec81 (by decide) (by decide) pass81

private def prec82 : ℕ := 0x2443243233642554853236343643422333454382345344343744334334343434443545333543443324444343533434523443333444453334433555233333343533453434323445732445535532264332263233433333323442433543423424433345433445344332453424433434333363344733333344244433345445439563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82 : vtest9 343972928 256 8192 prec82=true := by decide +kernel
private theorem cert82 : Covers 343972928 348167232 :=
  covers_nine 343972928 256 8192 prec82 (by decide) (by decide) pass82

private def prec83 : ℕ := 0x3434464343433333524363643332333343345345435333554264333324343444333532335443536334455364542245344536344343453434323334343444352323233644423363443343337435344433354543323353384454464342324444443423335343253354325434554433333453433445543334444244333643644623
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83 : vtest9 348167232 256 8192 prec83=true := by decide +kernel
private theorem cert83 : Covers 348167232 352361536 :=
  covers_nine 348167232 256 8192 prec83 (by decide) (by decide) pass83

private def prec84 : ℕ := 0x4543433443533344323343354344253334334462433435323534232433333535453246343434345645433353444354632354335345332323433234334344233243433355335233323453353423255433353243332343635463434543343363352374454374434355435436343234332233334332344334436333533443544444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84 : vtest9 352361536 256 8192 prec84=true := by decide +kernel
private theorem cert84 : Covers 352361536 356555840 :=
  covers_nine 352361536 256 8192 prec84 (by decide) (by decide) pass84

private def prec85 : ℕ := 0x3424533333433434465344544234544322443253362363335334733454344333432363243244823473533465444242323323373332333343433444232444364432554443453254323436333432433232443433343323343344333334344345346434453336334433333344333244542333353842433333343343324354745463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85 : vtest9 356555840 256 8192 prec85=true := by decide +kernel
private theorem cert85 : Covers 356555840 360750144 :=
  covers_nine 356555840 256 8192 prec85 (by decide) (by decide) pass85

private def prec86 : ℕ := 0x4335332433534443333452462347443354223254343235364333343333463332334343545332242423354433233475342353555345234336543444333342335444433333322434432422334323333434334353443223433243444334345444324232472542333633433545364333334633535454343235533323463334546323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86 : vtest9 360750144 256 8192 prec86=true := by decide +kernel
private theorem cert86 : Covers 360750144 364944448 :=
  covers_nine 360750144 256 8192 prec86 (by decide) (by decide) pass86

private def prec87 : ℕ := 0x3343733233233323524334433433428443434354343453333564433333353426444334442534424335275335345434534534343455433333423363323343433423346543333233564354423333245234335433622322333444333343433235342432333332333562346454356747343433254334333322433363234255236443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87 : vtest9 364944448 256 8192 prec87=true := by decide +kernel
private theorem cert87 : Covers 364944448 369138752 :=
  covers_nine 364944448 256 8192 prec87 (by decide) (by decide) pass87

private def prec88 : ℕ := 0x4243343334343433323343435544433342235243344233333433323354434425335233362343543422433254443234334324536244443244334433445425335243324543342533354344434333533255254445533352434634444333324344424344723385474442433333333333323543353245434435233534343523453234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88 : vtest9 369138752 256 8192 prec88=true := by decide +kernel
private theorem cert88 : Covers 369138752 373333056 :=
  covers_nine 369138752 256 8192 prec88 (by decide) (by decide) pass88

private def prec89 : ℕ := 0x34234333533532244624433334332644432344344342353333433434633433334343337353432333333433343433533243333542334444a3533335242332324235543336575334543544433333355333433574442344445543334333653335543434333354245333464632323325333533243543446434442724434244243445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89 : vtest9 373333056 256 8192 prec89=true := by decide +kernel
private theorem cert89 : Covers 373333056 377527360 :=
  covers_nine 373333056 256 8192 prec89 (by decide) (by decide) pass89

private def prec90 : ℕ := 0x4433573334333443433433433434235323433443334324543433442334342335434322344333332442523343323364345343233323522344434333342444353434332335345534323432325434443333334634345332443333344324633554333344434234455423324383344333323342346563454334544343233533253464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90 : vtest9 377527360 256 8192 prec90=true := by decide +kernel
private theorem cert90 : Covers 377527360 381721664 :=
  covers_nine 377527360 256 8192 prec90 (by decide) (by decide) pass90

private def prec91 : ℕ := 0x3644635662323354543344454374334323334453454443333343343343434326433333335343444333433567334444463343444434444347343434533443294355333534343336433443443374444244443324323232534433447424353345454444233324533433343645533443334433333334344544343444345352423334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91 : vtest9 381721664 256 8192 prec91=true := by decide +kernel
private theorem cert91 : Covers 381721664 385915968 :=
  covers_nine 381721664 256 8192 prec91 (by decide) (by decide) pass91

private def prec92 : ℕ := 0x3554334432833345332345353353324252235333434323254332436332433344335434435533344324322233754853343433423455234344434335445344223376443443343433323453445334234325463454437634443444332344423343353324393334445434633344354324433543433333554334545324456333436543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92 : vtest9 385915968 256 8192 prec92=true := by decide +kernel
private theorem cert92 : Covers 385915968 390110272 :=
  covers_nine 385915968 256 8192 prec92 (by decide) (by decide) pass92

private def prec93 : ℕ := 0x4233243323423423663433433733355335633524793354425532334243433324434334434434344365243433324254433543343323335233334333244333233435332632454433342353236344443343554332345332323443334234455334444444353333453225432334435343353437233433424433534334343236434353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93 : vtest9 390110272 256 8192 prec93=true := by decide +kernel
private theorem cert93 : Covers 390110272 394304576 :=
  covers_nine 390110272 256 8192 prec93 (by decide) (by decide) pass93

private def prec94 : ℕ := 0x3543532332443333334347425233344433324322443532332265243435452454324353552334333333353344354356334533566423444432323343333547333245445433523345444434432333353356335333333342443443334435353232344355345444445534444533335344354434643233534436532552333355333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94 : vtest9 394304576 256 8192 prec94=true := by decide +kernel
private theorem cert94 : Covers 394304576 398498880 :=
  covers_nine 394304576 256 8192 prec94 (by decide) (by decide) pass94

private def prec95 : ℕ := 0x4364253435544364542233343324656464553825524423542344235233423233434433343653533344347443233433434243325433533335423463335433433433634442643433735354333425443442423333432533345434353333433434423435445343484343432348322333333635344445364333334434833434332332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95 : vtest9 398498880 256 8192 prec95=true := by decide +kernel
private theorem cert95 : Covers 398498880 402693184 :=
  covers_nine 398498880 256 8192 prec95 (by decide) (by decide) pass95

private def prec96 : ℕ := 0x3633343433344443354244453433334433443343334376335423443343433335234434433533443344335344344233434632344634344433355534452463332443423533634435344234435424456434352333444344466323332645336433432233335323333322234464532345433543433234324323332234325333335342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96 : vtest9 402693184 256 8192 prec96=true := by decide +kernel
private theorem cert96 : Covers 402693184 406887488 :=
  covers_nine 402693184 256 8192 prec96 (by decide) (by decide) pass96

private def prec97 : ℕ := 0x3333333344354242435347335334235534344355343644325335634443242533636323343426323634652333444433435444442425354544355323244335254343533443333446333334444453642343434554443423333224332623435333232435343253334336543423442424434442343324353433633235444333265343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97 : vtest9 406887488 256 8192 prec97=true := by decide +kernel
private theorem cert97 : Covers 406887488 411081792 :=
  covers_nine 406887488 256 8192 prec97 (by decide) (by decide) pass97

private def prec98 : ℕ := 0x3462334633543335454233355443363435333532353352534333534343953332343234243353434343434464434223344434323344244342524533434243323646343442443245543334233654844435233345463333544337343443323433334533432332554552444424344565224443234333344443333552454744443224
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98 : vtest9 411081792 256 8192 prec98=true := by decide +kernel
private theorem cert98 : Covers 411081792 415276096 :=
  covers_nine 411081792 256 8192 prec98 (by decide) (by decide) pass98

private def prec99 : ℕ := 0x4344844434444334343352243453443333433534334434354324333423434443433433333542344535433334332433333434353224343536433233534433344335433433543335334444445454443345354673354342332333354332434353423433322423235542324334333434355353554624533523533533432332434334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99 : vtest9 415276096 256 8192 prec99=true := by decide +kernel
private theorem cert99 : Covers 415276096 419470400 :=
  covers_nine 415276096 256 8192 prec99 (by decide) (by decide) pass99

private def prec100 : ℕ := 0x5245334545442354453233533434473262432533423443233224424343323363443343434333446554434344343244433343344343435325433453724643345683364442433525363224433343243434435345534444433244437332434422334342533323573353233443533463332453423534333435326325433324543433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100 : vtest9 419470400 256 8192 prec100=true := by decide +kernel
private theorem cert100 : Covers 419470400 423664704 :=
  covers_nine 419470400 256 8192 prec100 (by decide) (by decide) pass100

private def prec101 : ℕ := 0x4362343934535434433535434353333236454354423534433332534635322435333344553235444433345442624544424333333233733454544442232343335344325324534364554355434447443343543243343444452243353633433332344443342544543439544333444344333333333334733333445435433323544324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101 : vtest9 423664704 256 8192 prec101=true := by decide +kernel
private theorem cert101 : Covers 423664704 427859008 :=
  covers_nine 423664704 256 8192 prec101 (by decide) (by decide) pass101

private def prec102 : ℕ := 0x44534243333242c4342433325432233623355643333433343365235333324452436423433346544342433233333333343443342333433423333543323433332353323244373343324334332544642333344635323343243334427334443439543432345633344633533222352353543234335633555375443433337553455433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102 : vtest9 427859008 256 8192 prec102=true := by decide +kernel
private theorem cert102 : Covers 427859008 432053312 :=
  covers_nine 427859008 256 8192 prec102 (by decide) (by decide) pass102

private def prec103 : ℕ := 0x5354333553433236233563524653452334423262234353343644343365244334346444433343354343322344323344344263363432353343344435633322424433253536324633433334243333435433364363333434465433442334443353534343333234433333543433443333442334537325235334234435334333334352
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103 : vtest9 432053312 256 8192 prec103=true := by decide +kernel
private theorem cert103 : Covers 432053312 436247616 :=
  covers_nine 432053312 256 8192 prec103 (by decide) (by decide) pass103

private def prec104 : ℕ := 0x33344334443455424a4274535543332333323343434323324344364273346272544443343333234443444322333443233534346233323336333333345453336383442442342453537233532444532434833433442644253353343444533463342333424434434435224433353333534538343733443444335243443245333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104 : vtest9 436247616 256 8192 prec104=true := by decide +kernel
private theorem cert104 : Covers 436247616 440441920 :=
  covers_nine 436247616 256 8192 prec104 (by decide) (by decide) pass104

private def prec105 : ℕ := 0x4322236445353443434342333233236334443264455434233433333432443443644335325545434444733342334253343443342333353443342263335343343332443424444432332442344343332433443334344333843345332625433533455534353343354334464562633342443435445443335444333523334342433424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105 : vtest9 440441920 256 8192 prec105=true := by decide +kernel
private theorem cert105 : Covers 440441920 444636224 :=
  covers_nine 440441920 256 8192 prec105 (by decide) (by decide) pass105

private def prec106 : ℕ := 0x3335635343232434343454323433842333254437353243437643364233534334424324333333247243233333343354343455325322432534343343643474223333544555235433353343433353435234332333354433453433453634354336327332346343243345443443442333233554762445344643235337453336523442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106 : vtest9 444636224 256 8192 prec106=true := by decide +kernel
private theorem cert106 : Covers 444636224 448830528 :=
  covers_nine 444636224 256 8192 prec106 (by decide) (by decide) pass106

private def prec107 : ℕ := 0x523333345333343533323533435333444422533333434535365243434323433434533332334633346443313854364373443336233553333524333334335357332232324654553542334454233454453235462434333333353333453553332433333334223394343523432456443444353334354332333373344444444a353424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107 : vtest9 448830528 256 8192 prec107=true := by decide +kernel
private theorem cert107 : Covers 448830528 453024832 :=
  covers_nine 448830528 256 8192 prec107 (by decide) (by decide) pass107

private def prec108 : ℕ := 0x3444444434533333433334333343333363333535435554432372634544353344335343524634434343422244632326324548443334333443644454355454333335334433543226324443224543346236353543554443543354253434344332335233424333444333533425343422552423435323644653433434245334534233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108 : vtest9 453024832 256 8192 prec108=true := by decide +kernel
private theorem cert108 : Covers 453024832 457219136 :=
  covers_nine 453024832 256 8192 prec108 (by decide) (by decide) pass108

private def prec109 : ℕ := 0x2632234333343443326326533433454446325233433334466444343452635523334347435326333423253235533434544442343433338334332434245243464334349334322333333335436443464355353353343344343222343324253425544344343343537533224323334343333435443534333543533523355334334344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109 : vtest9 457219136 256 8192 prec109=true := by decide +kernel
private theorem cert109 : Covers 457219136 461413440 :=
  covers_nine 457219136 256 8192 prec109 (by decide) (by decide) pass109

private def prec110 : ℕ := 0x6334323533334233346633442343333556344335544342336332445634344343343534323432439442344343633634434563643333344544643336343233245333323554434354333323434443333334344224433333343344444434644433443534243643423244482552333335344455323333234224544464343442345433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110 : vtest9 461413440 256 8192 prec110=true := by decide +kernel
private theorem cert110 : Covers 461413440 465607744 :=
  covers_nine 461413440 256 8192 prec110 (by decide) (by decide) pass110

private def prec111 : ℕ := 0x4433233244534342525434334443443344535635433634364234453333442325425324326344363334463543533455523343333224334522243523364335334333345332433332344544453553445236344353443344363334433653646454433643343455433345443522344534333534434332424435232424423644a43333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111 : vtest9 465607744 256 8192 prec111=true := by decide +kernel
private theorem cert111 : Covers 465607744 469802048 :=
  covers_nine 465607744 256 8192 prec111 (by decide) (by decide) pass111

private def prec112 : ℕ := 0x4445545534434444434334339443338443943446543325545734324543243444534323344444633342532333334332343333354444333373446343343332444435243534444623433443834224433445533443342443634534432347334344442334234467443443444443243443343453433533254374244433333532432534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112 : vtest9 469802048 256 8192 prec112=true := by decide +kernel
private theorem cert112 : Covers 469802048 473996352 :=
  covers_nine 469802048 256 8192 prec112 (by decide) (by decide) pass112

private def prec113 : ℕ := 0x5243433634436444423434245436422332223334934334555333233643643422253334334343454463345524333352334343245323353533343434233454334436345333334324323522245353343433235427422235334354457434357234534233333334424454433323335533352344433444635334343434244433335334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113 : vtest9 473996352 256 8192 prec113=true := by decide +kernel
private theorem cert113 : Covers 473996352 478190656 :=
  covers_nine 473996352 256 8192 prec113 (by decide) (by decide) pass113

private def prec114 : ℕ := 0x5433344244353232334233242364333334253534544343333433443334324423434433424333465343344543435445342423333334234543333423234536243342364335454543343333334434334443232453554444333244334323333333344445443232434334454422343322333444355234332344223334445533332353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114 : vtest9 478190656 256 8192 prec114=true := by decide +kernel
private theorem cert114 : Covers 478190656 482384960 :=
  covers_nine 478190656 256 8192 prec114 (by decide) (by decide) pass114

private def prec115 : ℕ := 0x4323344333333454533434423345237326322535344334333353233534533333234354452344333353444433335332237333322543334333333432344433324423523624233344335344424324545432333343332244433344343243344263334434353342344324345345343442333333543423255334444742543333426232
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115 : vtest9 482384960 256 8192 prec115=true := by decide +kernel
private theorem cert115 : Covers 482384960 486579264 :=
  covers_nine 482384960 256 8192 prec115 (by decide) (by decide) pass115

private def prec116 : ℕ := 0x5434323344443243324433336444332423353454353335334445543334433473345453333434355444232335454343453743235454433524525333432338433332453343522532633343333435346333553333353333423443334343343433313443354634465223353532533553734323232443343565433343224342533443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116 : vtest9 486579264 256 8192 prec116=true := by decide +kernel
private theorem cert116 : Covers 486579264 490773568 :=
  covers_nine 486579264 256 8192 prec116 (by decide) (by decide) pass116

private def prec117 : ℕ := 0x3437433363233424324474435624433543345432545534643423332332434422342422432424434633235442453634323644324244432335344334446354534325323333343443444323433443323335323346334332423334334433333244233434243523344233334343434433337444434332344334444333455453243443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117 : vtest9 490773568 256 8192 prec117=true := by decide +kernel
private theorem cert117 : Covers 490773568 494967872 :=
  covers_nine 490773568 256 8192 prec117 (by decide) (by decide) pass117

private def prec118 : ℕ := 0x6743533353233283453334343843434332534433244444444423545457544233533243445333443342423344534337463473443333344336333334234365443442343253324333552235573533432235233333334743332533284533433324343335234534345444432434443533334234326334453237433533335333233243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118 : vtest9 494967872 256 8192 prec118=true := by decide +kernel
private theorem cert118 : Covers 494967872 499162176 :=
  covers_nine 494967872 256 8192 prec118 (by decide) (by decide) pass118

private def prec119 : ℕ := 0x3433453343334343743434344525533335433434446343334333355343433534423424342335443425324333333343326326634332425454333333452333342652353335373444432433332435333323354444362735437334525232354354434243245583353534423342354334256252253634234235432333335445342742
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119 : vtest9 499162176 256 8192 prec119=true := by decide +kernel
private theorem cert119 : Covers 499162176 503356480 :=
  covers_nine 499162176 256 8192 prec119 (by decide) (by decide) pass119

private def prec120 : ℕ := 0x4344445326443343343445332333333456245454353353254444435333432433435344334434463436334434532353344433353424344339343543352344353443533363423332363335345335652342442543533243233335343337433645432333334554445453433442233443443335353334424323343323453363433342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120 : vtest9 503356480 256 8192 prec120=true := by decide +kernel
private theorem cert120 : Covers 503356480 507550784 :=
  covers_nine 503356480 256 8192 prec120 (by decide) (by decide) pass120

private def prec121 : ℕ := 0x5332434544344443325536253333333433445423434444334223535343442333334433363443543334333344423332462533433433338243333753533344354334344534534336533446443363364333454423343232743534423434343345533343333644344343333433344355433332354334424334334454533534334523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121 : vtest9 507550784 256 8192 prec121=true := by decide +kernel
private theorem cert121 : Covers 507550784 511745088 :=
  covers_nine 507550784 256 8192 prec121 (by decide) (by decide) pass121

private def prec122 : ℕ := 0x5244533343334324524444244364623543444452324443233334243365453235443334353644334435534434333335344333653543433443564434543742335344534525334534644434344433343344434254432225433346424354435433375543434343432434342334243253533333343335425244424453444445433432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122 : vtest9 511745088 256 8192 prec122=true := by decide +kernel
private theorem cert122 : Covers 511745088 515939392 :=
  covers_nine 511745088 256 8192 prec122 (by decide) (by decide) pass122

private def prec123 : ℕ := 0x3444646424433345343232342525343273342434332342333544348343343323634235333353432333433255344365252344354325343334342243323433453355334335545333236442323334433443544335454272343324533243333334423343355444363433233324324433444334434334233433243543434422343345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123 : vtest9 515939392 256 8192 prec123=true := by decide +kernel
private theorem cert123 : Covers 515939392 520133696 :=
  covers_nine 515939392 256 8192 prec123 (by decide) (by decide) pass123

private def prec124 : ℕ := 0x4433443933444445544343364332233333343453433334435442343332243553343332333343353433533333334334434543453233423344523353323445533343363463342323353243343363333323343443633323443334533444453335453435444345424333253562334334663333432432244424443442453435335333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124 : vtest9 520133696 256 8192 prec124=true := by decide +kernel
private theorem cert124 : Covers 520133696 524328000 :=
  covers_nine 520133696 256 8192 prec124 (by decide) (by decide) pass124

private def prec125 : ℕ := 0x3534234323345345433342333434342334432243343444335344433323333443433264623344263324243334333333444355435332233243423333435636344355344433533334455735444334336344454233643343453345233333553333344344233433333234245334235233334535234343444534324334534444364426
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125 : vtest9 524328000 256 8192 prec125=true := by decide +kernel
private theorem cert125 : Covers 524328000 528522304 :=
  covers_nine 524328000 256 8192 prec125 (by decide) (by decide) pass125

private def prec126 : ℕ := 0x3522422344258223323433223553344343453333355433335334324733342343333343233336344323463334363443433363423343634332344355545364344432252443334355333342424843344445233854434534333334433532234234343353353344423344443233333323443533633464333655442544463344233344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126 : vtest9 528522304 256 8192 prec126=true := by decide +kernel
private theorem cert126 : Covers 528522304 532716608 :=
  covers_nine 528522304 256 8192 prec126 (by decide) (by decide) pass126

private def prec127 : ℕ := 0x3333543455423343433332533364545433562233424443453423443734342363323246332453343233336443434345436443634424344582634342533432434332264233453343322644534543553332433333443232334424443324344335434534343333354633333465233234544223454353843353445343335742443454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127 : vtest9 532716608 256 8192 prec127=true := by decide +kernel
private theorem cert127 : Covers 532716608 536910912 :=
  covers_nine 532716608 256 8192 prec127 (by decide) (by decide) pass127

private def prec128 : ℕ := 0x3334376432443434323363254443443333344323333224324354352254435333335453345334334333334333462442442324464344344543344343335243544443334432444458454344343343533444254343344442333635734233642323433353454464455343344544225552444354522323332353344323334442423433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128 : vtest9 536910912 256 8192 prec128=true := by decide +kernel
private theorem cert128 : Covers 536910912 541105216 :=
  covers_nine 536910912 256 8192 prec128 (by decide) (by decide) pass128

private def prec129 : ℕ := 0x5244343224363443433654444433425434253235435333334253443544332464333256424325324233233353643343353434464434352334563433333432233353526333443343445545446523433433534336332343334233533272454233344364442433333336543245454343533443452353353432244343465334424343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129 : vtest9 541105216 256 8192 prec129=true := by decide +kernel
private theorem cert129 : Covers 541105216 545299520 :=
  covers_nine 541105216 256 8192 prec129 (by decide) (by decide) pass129

private def prec130 : ℕ := 0x4343336435345333322332422355335432454335347543344434443333492342523445433544444553632423444243325333547332433453443454943453429434335423334233322533223324322344325332324444343333333344345333353543233424223533443334433343353434223342334353344454323353353243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130 : vtest9 545299520 256 8192 prec130=true := by decide +kernel
private theorem cert130 : Covers 545299520 549493824 :=
  covers_nine 545299520 256 8192 prec130 (by decide) (by decide) pass130

private def prec131 : ℕ := 0x3334335334333433344254343363433423325633444334534524253253433544333453463454324445433533373333443333335345433333333443443536533333343434334323235325432644433552322334344653333333344334354353435424534354363423443435335433444433345245443336534323333533343464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131 : vtest9 549493824 256 8192 prec131=true := by decide +kernel
private theorem cert131 : Covers 549493824 553688128 :=
  covers_nine 549493824 256 8192 prec131 (by decide) (by decide) pass131

private def prec132 : ℕ := 0x3543332443335354446443533432433364333554244344543335233574423444352453433324443434334343332633243563433343223643333533533454222733432442233444333324234534642363453343344343554435445445343434232355444334326443533534332344356332334733633253333334333334222333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132 : vtest9 553688128 256 8192 prec132=true := by decide +kernel
private theorem cert132 : Covers 553688128 557882432 :=
  covers_nine 553688128 256 8192 prec132 (by decide) (by decide) pass132

private def prec133 : ℕ := 0x4554333435344534433334424435654343355442444364544333534444332334634355334232353554443433636343333344343343443265543432334343332465433434425444245453742243534633444333342445532444252453233364432444233227436645264544344434673345245634433352233423232235333323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133 : vtest9 557882432 256 8192 prec133=true := by decide +kernel
private theorem cert133 : Covers 557882432 562076736 :=
  covers_nine 557882432 256 8192 prec133 (by decide) (by decide) pass133

private def prec134 : ℕ := 0x6342334332443233362434453344444333353564434352322332453424333445553433334344333334443344443543233436345342437533233234242343343334324243542435335933534333333333233423435344343353353244434433354523443452333432672333433233345344353444334435235323346524444243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134 : vtest9 562076736 256 8192 prec134=true := by decide +kernel
private theorem cert134 : Covers 562076736 566271040 :=
  covers_nine 562076736 256 8192 prec134 (by decide) (by decide) pass134

private def prec135 : ℕ := 0x3333425344342443253345333444533343232433354332432625332432335443434422243324334a55334354344442433245544342543343334233657333422343634344333352433333345354444323442363564433444533445544343545433425624364234254353434622343424353333564223533253443433333423343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135 : vtest9 566271040 256 8192 prec135=true := by decide +kernel
private theorem cert135 : Covers 566271040 570465344 :=
  covers_nine 566271040 256 8192 prec135 (by decide) (by decide) pass135

private def prec136 : ℕ := 0x333235433443443634343425442433334446345433333646334334243432443234432545224455434363342252334763252626244433346244532324453333333353363543343a233435233234334435344444344445343443333546533452452443333333526433334334243422334436234344333435535643433242626535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136 : vtest9 570465344 256 8192 prec136=true := by decide +kernel
private theorem cert136 : Covers 570465344 574659648 :=
  covers_nine 570465344 256 8192 prec136 (by decide) (by decide) pass136

private def prec137 : ℕ := 0x3542333342242342333353343443334443442335233335322523353533342524336644442343442463333223334434324433343332322434333334454434434443453333235254433253274233443332345334333332333335555434444233645533624334343433344444524265346333644333423434342354334434624333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137 : vtest9 574659648 256 8192 prec137=true := by decide +kernel
private theorem cert137 : Covers 574659648 578853952 :=
  covers_nine 574659648 256 8192 prec137 (by decide) (by decide) pass137

private def prec138 : ℕ := 0x6643243333234335633542533453222243354343344334334433235332343423343353452333242334442343444324355354224243454537444325333333532436553333334443335244343444353243525332233343266333443332333643333544544434254345334344434243343333375324333245433233234234453332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138 : vtest9 578853952 256 8192 prec138=true := by decide +kernel
private theorem cert138 : Covers 578853952 583048256 :=
  covers_nine 578853952 256 8192 prec138 (by decide) (by decide) pass138

private def prec139 : ℕ := 0x6435254336433324354444234543463233435345454433533525443735434345423224352335245355433434324364542547334443343336244363335333624442435354343344533443443335334342334334343343434243362263453543543433455743453525433433333434333346553423243433644335332553433354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139 : vtest9 583048256 256 8192 prec139=true := by decide +kernel
private theorem cert139 : Covers 583048256 587242560 :=
  covers_nine 583048256 256 8192 prec139 (by decide) (by decide) pass139

private def prec140 : ℕ := 0x2334325844333443352346535424363434325455442343346324324462333243343423323234552333333333323343544344245335242532332333323332443325332443433343343434323432334355343327343532323323343432453345332354334553323334643332344335334343235332234453323233333225336365
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140 : vtest9 587242560 256 8192 prec140=true := by decide +kernel
private theorem cert140 : Covers 587242560 591436864 :=
  covers_nine 587242560 256 8192 prec140 (by decide) (by decide) pass140

private def prec141 : ℕ := 0x3346453634343443454454544453434433543345323534233443345346334532433344333344233443433343353343463352543334353655436344333344238234633523353334333335432354453443334455335342453434343452364355344622434353324535235433333443533435343346423346335543443343433342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141 : vtest9 591436864 256 8192 prec141=true := by decide +kernel
private theorem cert141 : Covers 591436864 595631168 :=
  covers_nine 591436864 256 8192 prec141 (by decide) (by decide) pass141

private def prec142 : ℕ := 0x3433732344334443633232344524335333464335324263433333335423532553333434443434333753344322243365434333372543343362335334323253442344234333423453343343534434554333443533353323554476544434353454324556343334434342243433444324344442554243573344362536234453234534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142 : vtest9 595631168 256 8192 prec142=true := by decide +kernel
private theorem cert142 : Covers 595631168 599825472 :=
  covers_nine 595631168 256 8192 prec142 (by decide) (by decide) pass142

private def prec143 : ℕ := 0x2242445244334543423334363323353453636544333333333332466373345233444273443452533343443333323242454433534252444343443254324323533264334434433335343342334325332244433333533324443433343243433534253333235233222323322325435644443364434644345643332233423333436344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143 : vtest9 599825472 256 8192 prec143=true := by decide +kernel
private theorem cert143 : Covers 599825472 604019776 :=
  covers_nine 599825472 256 8192 prec143 (by decide) (by decide) pass143

private def prec144 : ℕ := 0x3333555264335334458234533333344452533334543454464434333323444364332523944452333554344356764333443333333554333364544426543332343333437333334342434333535333433334625347344344334343334423354322322433733244333544453364635354424452434464644563244374254335624342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144 : vtest9 604019776 256 8192 prec144=true := by decide +kernel
private theorem cert144 : Covers 604019776 608214080 :=
  covers_nine 604019776 256 8192 prec144 (by decide) (by decide) pass144

private def prec145 : ℕ := 0x3533444434423333333333345363554333333343423446353532364334432633335433343433544445533244333445395543454325444433233343333433424435344323722553335333442433433335235335343436633334434343553533634435354433455633444335445445233436364223433422443554342233233354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145 : vtest9 608214080 256 8192 prec145=true := by decide +kernel
private theorem cert145 : Covers 608214080 612408384 :=
  covers_nine 608214080 256 8192 prec145 (by decide) (by decide) pass145

private def prec146 : ℕ := 0x3323333424336344332253443745534426434424324433235334434434443344362354546434335336734442443743344444434455543334332433545343322333424463243222354334344332444543333334432464343434434445233447335353234233343443443335334323443433434434435632333533373634342354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146 : vtest9 612408384 256 8192 prec146=true := by decide +kernel
private theorem cert146 : Covers 612408384 616602688 :=
  covers_nine 612408384 256 8192 prec146 (by decide) (by decide) pass146

private def prec147 : ℕ := 0x3583343324333455243445344436334444343356243333343323434236453343633333423254322344633443243433463434443454445333335334343253254755424423433363343243543344323645443423344875444343345353434334423264334734253453322444333343544443343343453433354323454333323462
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147 : vtest9 616602688 256 8192 prec147=true := by decide +kernel
private theorem cert147 : Covers 616602688 620796992 :=
  covers_nine 616602688 256 8192 prec147 (by decide) (by decide) pass147

private def prec148 : ℕ := 0x7244433324324343423422524434433534343534434335344333336423353235543364333343532244334234223423245433443344553333565543443362333623635433374334542564333272333245334455434453476633463653343253235353434732666424233344334434234335344424245443332522333234543344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148 : vtest9 620796992 256 8192 prec148=true := by decide +kernel
private theorem cert148 : Covers 620796992 624991296 :=
  covers_nine 620796992 256 8192 prec148 (by decide) (by decide) pass148

private def prec149 : ℕ := 0x2425444234333235243234334335344244323234364233354542346444344643356333434333253533334532334344746434435425434347443323334343353355342354433212434322333354333433443327235433335443345345343523434443335443323335433433424445543333533534333354332544225333333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149 : vtest9 624991296 256 8192 prec149=true := by decide +kernel
private theorem cert149 : Covers 624991296 629185600 :=
  covers_nine 624991296 256 8192 prec149 (by decide) (by decide) pass149

private def prec150 : ℕ := 0x3224466444334534332435333363533335353233335334343533433524332342333453333364442433632553253325235342433536733323354223534337443534363524352423235347343333464334423324234344432344533234344233445426324334465453285353433343323443443434663425533433245455452834
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150 : vtest9 629185600 256 8192 prec150=true := by decide +kernel
private theorem cert150 : Covers 629185600 633379904 :=
  covers_nine 629185600 256 8192 prec150 (by decide) (by decide) pass150

private def prec151 : ℕ := 0x3633452343433233334434333534343334343244333436347543525643443444536232238384434533453433236334335433333322354434253453234443546343433343322444546324453124332433452264334344345424433435335463343532423323534533334335524335246473533324634554233525234335432344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151 : vtest9 633379904 256 8192 prec151=true := by decide +kernel
private theorem cert151 : Covers 633379904 637574208 :=
  covers_nine 633379904 256 8192 prec151 (by decide) (by decide) pass151

private def prec152 : ℕ := 0x6442364333523342645334334334443453475522233434343434645242436323363344234344433334233444536334362264434534454466235233333432564534643343443563424232343352424233533425333239534654473333343542533343442334423257442533344336342333445633333433353324332343334223
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152 : vtest9 637574208 256 8192 prec152=true := by decide +kernel
private theorem cert152 : Covers 637574208 641768512 :=
  covers_nine 637574208 256 8192 prec152 (by decide) (by decide) pass152

private def prec153 : ℕ := 0x4445336433342435334344443343234455358835524323244334344424643333325373335333423333433344344455424423466548454434434233544363323442443345527223433433353363224335334245333533445226423534243343354322345542544233434453433333333334433345343334433625235333433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153 : vtest9 641768512 256 8192 prec153=true := by decide +kernel
private theorem cert153 : Covers 641768512 645962816 :=
  covers_nine 641768512 256 8192 prec153 (by decide) (by decide) pass153

private def prec154 : ℕ := 0x3344444443434266233354725432243723434334463332233542433353333333523455323444334345223272344344423436542434453454335523423333343463734353332534334334343333333342432845443443444624333344433434335444543433444342247433435333334353326324433346543523362354532134
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154 : vtest9 645962816 256 8192 prec154=true := by decide +kernel
private theorem cert154 : Covers 645962816 650157120 :=
  covers_nine 645962816 256 8192 prec154 (by decide) (by decide) pass154

private def prec155 : ℕ := 0x3333335322733234433253343375353362335344234555453433633444333433233433336323322463452343433233253433644544463354423546455234333533435423433334325434333454324322344343443462324345435334353244433333233243423433434453632432434335543343353573335343333353423334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155 : vtest9 650157120 256 8192 prec155=true := by decide +kernel
private theorem cert155 : Covers 650157120 654351424 :=
  covers_nine 650157120 256 8192 prec155 (by decide) (by decide) pass155

private def prec156 : ℕ := 0x3333434343334243435424343553344345456353634335533433353433353433234323434353334343444344323345453333333442343343632435343433335322623336533243353333343234444343244236263243444333323344324243354334333633254445253343555444644433542345333444344474324334642324
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156 : vtest9 654351424 256 8192 prec156=true := by decide +kernel
private theorem cert156 : Covers 654351424 658545728 :=
  covers_nine 654351424 256 8192 prec156 (by decide) (by decide) pass156

private def prec157 : ℕ := 0x4533533355234433344345543344334424423453434454424334236244332542343334654544333533343344633433444563252434332234382323423733334432333344625344223344474422244353654344335625444333332333463435444534634434545344435334343264434442323541343344333474433333343523
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157 : vtest9 658545728 256 8192 prec157=true := by decide +kernel
private theorem cert157 : Covers 658545728 662740032 :=
  covers_nine 658545728 256 8192 prec157 (by decide) (by decide) pass157

private def prec158 : ℕ := 0x2325343435634343354335323533352253334345354324244334344533234553334424737343334443444435462332443455433233333425223534462226233344434334333333242544433434244343622333333542443334533236253334336233543333333426524553424443642335553353434234323443523353752535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158 : vtest9 662740032 256 8192 prec158=true := by decide +kernel
private theorem cert158 : Covers 662740032 666934336 :=
  covers_nine 662740032 256 8192 prec158 (by decide) (by decide) pass158

private def prec159 : ℕ := 0x4433453344335344555263332333544364324333265443533442443435643233324433233353333453432333533335433333334234323335434343483434335334523635333444357444346443833443244344343343342455443223363424432844443534432255323462336353345243433333443325232343233334342434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159 : vtest9 666934336 256 8192 prec159=true := by decide +kernel
private theorem cert159 : Covers 666934336 671128640 :=
  covers_nine 666934336 256 8192 prec159 (by decide) (by decide) pass159

private def prec160 : ℕ := 0x3443333333344442433334332344547435333644336543355334543745645344343444224534454332335523553324454333433333244443243924434344332444354233444434332332436354335444272333433334633346423233333344334823333442342542444343344533533335452344454565444444335423343643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160 : vtest9 671128640 256 8192 prec160=true := by decide +kernel
private theorem cert160 : Covers 671128640 675322944 :=
  covers_nine 671128640 256 8192 prec160 (by decide) (by decide) pass160

private def prec161 : ℕ := 0x3444322423345353337553333332533374433244323352425422532443443542455332333453243234344334354345463244243444475444343233334233544336442433443444476433324453325243423443234545663253334324553344353623533345242434323435354243435443442442444423533322533244232424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161 : vtest9 675322944 256 8192 prec161=true := by decide +kernel
private theorem cert161 : Covers 675322944 679517248 :=
  covers_nine 675322944 256 8192 prec161 (by decide) (by decide) pass161

private def prec162 : ℕ := 0x3533353634432233355444323533464342232354334633353435345343433334323433335543234455325433354444536452333343242545443543335223433546435333344332353473434443334343333443235525334443345345334442753422435436343544333434355225344335426334235643323242443434442434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162 : vtest9 679517248 256 8192 prec162=true := by decide +kernel
private theorem cert162 : Covers 679517248 683711552 :=
  covers_nine 679517248 256 8192 prec162 (by decide) (by decide) pass162

private def prec163 : ℕ := 0x3334443763336433356343446233443343423323364332342523245333423635443443544333522232344434322333343442333433463233242533423435444342343434435443325332424543244437323234433434333224634332335422443634334434383434653333434433422353244346343934332644333354343335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163 : vtest9 683711552 256 8192 prec163=true := by decide +kernel
private theorem cert163 : Covers 683711552 687905856 :=
  covers_nine 683711552 256 8192 prec163 (by decide) (by decide) pass163

private def prec164 : ℕ := 0x2223433334433333434534243762342524334443354274233355434436233424343334653433333454345443433333442354344433443444463454344334234432353424553335344454353333343457443323254443643443532453444342432454243435334344333232433524533444244223323334263345654453433574
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164 : vtest9 687905856 256 8192 prec164=true := by decide +kernel
private theorem cert164 : Covers 687905856 692100160 :=
  covers_nine 687905856 256 8192 prec164 (by decide) (by decide) pass164

private def prec165 : ℕ := 0x3333322334343334333244343353243333452644435344453434554333434343344434555444544333562333443442243322234433344333652532433334334534334443433624222425334343326333354335323333434433345443343453234645433552242345443334334333344443425464372333442455444344343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165 : vtest9 692100160 256 8192 prec165=true := by decide +kernel
private theorem cert165 : Covers 692100160 696294464 :=
  covers_nine 692100160 256 8192 prec165 (by decide) (by decide) pass165

private def prec166 : ℕ := 0x5433432334435435243334543233233362232453325325354432343433443386424453343322343343644334644233535222432344524343324234257352333334333543343324342333444355432253562534323434332344355423263444333444433324433433244344443533343333445344334233443233345533343435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166 : vtest9 696294464 256 8192 prec166=true := by decide +kernel
private theorem cert166 : Covers 696294464 700488768 :=
  covers_nine 696294464 256 8192 prec166 (by decide) (by decide) pass166

private def prec167 : ℕ := 0x434343447434533444243333534453434333433434463343334366434533423233333334644634243464343336434553333353535334333362434424555343543345363434533345437b445373346324434343435243333334432234323553423333364245333543334544568343352224344263335434243333335345337335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167 : vtest9 700488768 256 8192 prec167=true := by decide +kernel
private theorem cert167 : Covers 700488768 704683072 :=
  covers_nine 700488768 256 8192 prec167 (by decide) (by decide) pass167

private def prec168 : ℕ := 0x4333243233443433425234323353235445353233354343432336733333443224443244462343332534433433353334355432234332644333435344325333433325434433373333545424333324342433334345444364435233433433345532437532334353245543235343233433243323453353233434534443373344333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168 : vtest9 704683072 256 8192 prec168=true := by decide +kernel
private theorem cert168 : Covers 704683072 708877376 :=
  covers_nine 704683072 256 8192 prec168 (by decide) (by decide) pass168

private def prec169 : ℕ := 0x4633344622533533433334345244544443552463534544334545343343433555633233434454465333633423434533343334343333335635435354242223453243343344535233355534634423344434432235343345433445323434333432325433444442524334245433322332533833343343433432353433457345435744
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169 : vtest9 708877376 256 8192 prec169=true := by decide +kernel
private theorem cert169 : Covers 708877376 713071680 :=
  covers_nine 708877376 256 8192 prec169 (by decide) (by decide) pass169

private def prec170 : ℕ := 0x3333443364554344326323334254463332433454535434442443233423334633333234345452534334233344433332323493434363333332323322323526444332443333232333432344343233443544443434433433344343443434345323364433253463443344333344323444323433333244333645553443334443334342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170 : vtest9 713071680 256 8192 prec170=true := by decide +kernel
private theorem cert170 : Covers 713071680 717265984 :=
  covers_nine 713071680 256 8192 prec170 (by decide) (by decide) pass170

private def prec171 : ℕ := 0x3542242343433445534333334333334243353434432535355363344343334543433235335465343433433254333434434344423525436352433355363533435277233454222445334343345433233633333333233324324233344423523424343343334342322334433343433493323424342444343333333222733446343533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171 : vtest9 717265984 256 8192 prec171=true := by decide +kernel
private theorem cert171 : Covers 717265984 721460288 :=
  covers_nine 717265984 256 8192 prec171 (by decide) (by decide) pass171

private def prec172 : ℕ := 0x3234334452554323324432423234444335342444343443343332355434344233523543342355432343333433543453263336434532343434234523434443353544333434335233434242333352544323334353443633344333333223675433533333342332245442344333435444334443422432334353335355254532356243
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172 : vtest9 721460288 256 8192 prec172=true := by decide +kernel
private theorem cert172 : Covers 721460288 725654592 :=
  covers_nine 721460288 256 8192 prec172 (by decide) (by decide) pass172

private def prec173 : ℕ := 0x4236234265462342443333543332532443332443234443443443522364363245224335433548634443342343434343353243334243442335453452377233333333344243444537543446343443635433535334444332443323323344333735422432423334454463433332333333534335343334334523343333433443354342
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173 : vtest9 725654592 256 8192 prec173=true := by decide +kernel
private theorem cert173 : Covers 725654592 729848896 :=
  covers_nine 725654592 256 8192 prec173 (by decide) (by decide) pass173

private def prec174 : ℕ := 0x4443334524533463374433332334333363244245342342334525542334433433335335333444443633454234444533443453324433434433343333533335235344332552853334343434322354233343353444334343535342534334632333554332453245334433456442445544645752344335335443233424334455436333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174 : vtest9 729848896 256 8192 prec174=true := by decide +kernel
private theorem cert174 : Covers 729848896 734043200 :=
  covers_nine 729848896 256 8192 prec174 (by decide) (by decide) pass174

private def prec175 : ℕ := 0x4434533343433554443344233435333333335347434552346333443324433333545536433453352454444554343454335533345444324434333334334333255442333434555343264444353234435345353454434433254432536332633344453343644333353432332244432262432442333244335383233443233453345444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175 : vtest9 734043200 256 8192 prec175=true := by decide +kernel
private theorem cert175 : Covers 734043200 738237504 :=
  covers_nine 734043200 256 8192 prec175 (by decide) (by decide) pass175

private def prec176 : ℕ := 0x2344353234463334433243356524432444343344424523233535342335344243435353464426233333347623442334342323334444324433535423333336335344353324324323632342523334434355324452564425535333334473444334532454233333443335433435442434424464323343343526435435345323435233
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176 : vtest9 738237504 256 8192 prec176=true := by decide +kernel
private theorem cert176 : Covers 738237504 742431808 :=
  covers_nine 738237504 256 8192 prec176 (by decide) (by decide) pass176

private def prec177 : ℕ := 0x3423733435434343342333343246232333333443232736333233354343332545233544324343245535343333333343442433343434435423534244444434363433553423724342343343444333544444352325433354433433645354234423534433544432453235422322446544743455653335254243433433443344444434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177 : vtest9 742431808 256 8192 prec177=true := by decide +kernel
private theorem cert177 : Covers 742431808 746626112 :=
  covers_nine 742431808 256 8192 prec177 (by decide) (by decide) pass177

private def prec178 : ℕ := 0x3323543343333234453443443432433543555733333552443534433424343343436232233436434334334354322354334433333443342435244333243344244333223453432355323443234443234334433344353354426435343442333345443344343333343545334322447235322243434344355334432234244437533334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178 : vtest9 746626112 256 8192 prec178=true := by decide +kernel
private theorem cert178 : Covers 746626112 750820416 :=
  covers_nine 746626112 256 8192 prec178 (by decide) (by decide) pass178

private def prec179 : ℕ := 0x3343553334734334235643234436234333343344334343242343475334443336452236343323232324443323443433244353434444445543444332234443324333354537443355336564356336453544433433334535363424333436543433445243353245443543345344433634325244334252545423442533425262333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179 : vtest9 750820416 256 8192 prec179=true := by decide +kernel
private theorem cert179 : Covers 750820416 755014720 :=
  covers_nine 750820416 256 8192 prec179 (by decide) (by decide) pass179

private def prec180 : ℕ := 0x2443344543346334633233542234324453443335643334225344322623344353335643334333323543534333343435344445353425325254325563333433543535423337342434332346434343243332343445344543333233444325333443354453343232343323434234344534333423343343345553342433325344344443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180 : vtest9 755014720 256 8192 prec180=true := by decide +kernel
private theorem cert180 : Covers 755014720 759209024 :=
  covers_nine 755014720 256 8192 prec180 (by decide) (by decide) pass180

private def prec181 : ℕ := 0x34423433643343353445335545432334239544364333353342443323333344334233353223433244444344233434534374434434346442442433332634433364443423324334363335a5442453345244243452443335435423445232534254423424342632423354533343443233638446244434333344443343544343344443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181 : vtest9 759209024 256 8192 prec181=true := by decide +kernel
private theorem cert181 : Covers 759209024 763403328 :=
  covers_nine 759209024 256 8192 prec181 (by decide) (by decide) pass181

private def prec182 : ℕ := 0x2433324433535333353523342424232343583342933335563345334334443433236352344433432623335344362254445523543234344634334324344323254432433432352444334633332333443453334434334635443335555433344225425332334654342344433563373554334434333436354434353233333325343473
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182 : vtest9 763403328 256 8192 prec182=true := by decide +kernel
private theorem cert182 : Covers 763403328 767597632 :=
  covers_nine 763403328 256 8192 prec182 (by decide) (by decide) pass182

private def prec183 : ℕ := 0x2325344634433344333355535244355334333435373432332343565443337445537332353533334434434342532452334644356332444423324322244234433342244433333334484334333245235533422424332443354443343433332422337343334543573244634433333333353222634344345832633332373333355533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183 : vtest9 767597632 256 8192 prec183=true := by decide +kernel
private theorem cert183 : Covers 767597632 771791936 :=
  covers_nine 767597632 256 8192 prec183 (by decide) (by decide) pass183

private def prec184 : ℕ := 0x4334543553343234443473533343233335345433234334135326333455353373464333533443335433634443563562445544323333344234223324333333433334333245942274544434533422333435444233633323653543345433344332322342344232353443335533324363425234433444442322334334435333343535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184 : vtest9 771791936 256 8192 prec184=true := by decide +kernel
private theorem cert184 : Covers 771791936 775986240 :=
  covers_nine 771791936 256 8192 prec184 (by decide) (by decide) pass184

private def prec185 : ℕ := 0x5243344445235256833435344434344453385343324535643343633443333555243365334543335535452353253534333335334423325344333244343444353332443343443333554425344335543344332333336442336332438344344334534242332235325443345324334332322533543325346434436334224534532332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185 : vtest9 775986240 256 8192 prec185=true := by decide +kernel
private theorem cert185 : Covers 775986240 780180544 :=
  covers_nine 775986240 256 8192 prec185 (by decide) (by decide) pass185

private def prec186 : ℕ := 0x2352533335523543533453543357744434353343523423433332633336442436442333433536334432434354234293453342334443333534224235443433324244353433344433333433344243354532352723334345334254332542343332433532445255343233955444343433253332533334434333533563233333344234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186 : vtest9 780180544 256 8192 prec186=true := by decide +kernel
private theorem cert186 : Covers 780180544 784374848 :=
  covers_nine 780180544 256 8192 prec186 (by decide) (by decide) pass186

private def prec187 : ℕ := 0x4233442333234344333633344334562334522343444842233343543343235445324433343553322424533633334434663333232534345324333444334433234343432444443542542543353444554465433243533233344532233343433533546263443645434443344344364363433334434233333432354446234438443323
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187 : vtest9 784374848 256 8192 prec187=true := by decide +kernel
private theorem cert187 : Covers 784374848 788569152 :=
  covers_nine 784374848 256 8192 prec187 (by decide) (by decide) pass187

private def prec188 : ℕ := 0x4327324233452539264353352356443453333463359242233523333433335323434445244363533247355236344334442454343552332325334334234233234525333333623434363344424254454344233342442633544453633332234624433435545843333334323344434354334543233355332633244343343363234335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188 : vtest9 788569152 256 8192 prec188=true := by decide +kernel
private theorem cert188 : Covers 788569152 792763456 :=
  covers_nine 788569152 256 8192 prec188 (by decide) (by decide) pass188

private def prec189 : ℕ := 0x5843245635432434344333443434434434233344423323544424435433333242433443244324355354255554243442333345242343723473333452523444535433243334243236334334343454544442443444333433234424455433553444443434233242224553323435244344343333433443345623343534334324244353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189 : vtest9 792763456 256 8192 prec189=true := by decide +kernel
private theorem cert189 : Covers 792763456 796957760 :=
  covers_nine 792763456 256 8192 prec189 (by decide) (by decide) pass189

private def prec190 : ℕ := 0x4244542444324347362542346234342345633255443343433323343623533442854333432533462334332343434323345442334436433333453433553432444433343533333443243324343723234633323445433335534324323344444244425333333243634435443433633333534333435424344244235323333533433354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190 : vtest9 796957760 256 8192 prec190=true := by decide +kernel
private theorem cert190 : Covers 796957760 801152064 :=
  covers_nine 796957760 256 8192 prec190 (by decide) (by decide) pass190

private def prec191 : ℕ := 0x8643533443333333543344224333225534333435443433344544445254345634323653432343242333434454534633284234453443354444334564236333432554334342343354445345334624343624335434346444333332424333644523323443333333323442433343232452434245533344343333423354324433454343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191 : vtest9 801152064 256 8192 prec191=true := by decide +kernel
private theorem cert191 : Covers 801152064 805346368 :=
  covers_nine 801152064 256 8192 prec191 (by decide) (by decide) pass191

private def prec192 : ℕ := 0x3542233443344433543354676334433463456233353435533343344434553465534543424343345333354643553344545433234253444234533354333323543433443223543434432443233944323254535453437335434233533323334323244333345444343433355332433433433425453434234335453443633234654334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192 : vtest9 805346368 256 8192 prec192=true := by decide +kernel
private theorem cert192 : Covers 805346368 809540672 :=
  covers_nine 805346368 256 8192 prec192 (by decide) (by decide) pass192

private def prec193 : ℕ := 0x4243334334554334633234533433235444624335334323334253454543443454444233335363344525433334543342253343544446333344624434227454434333443353382332333544323343433344653334533343234444345336433344343336234323342454444834453342336433542433233333333233422434633334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193 : vtest9 809540672 256 8192 prec193=true := by decide +kernel
private theorem cert193 : Covers 809540672 813734976 :=
  covers_nine 809540672 256 8192 prec193 (by decide) (by decide) pass193

private def prec194 : ℕ := 0x3243443353343534443463454343322433243342344555435443332344444443443336534434444243344433343523324353332335433443323435233344347323433343445443533133433453334254434423352332254753533434645333352353335453573433533445444447433343432445453333433465423433343544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194 : vtest9 813734976 256 8192 prec194=true := by decide +kernel
private theorem cert194 : Covers 813734976 817929280 :=
  covers_nine 813734976 256 8192 prec194 (by decide) (by decide) pass194

private def prec195 : ℕ := 0x24352333332453534333527554443524462243422324433643453544433333335543433433333335444243545433332243244333345323443354534434343543543434333345335a3343343336444534333443526244443333543335334453433233435432344443334365334444245444335442352233453343343433325524
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195 : vtest9 817929280 256 8192 prec195=true := by decide +kernel
private theorem cert195 : Covers 817929280 822123584 :=
  covers_nine 817929280 256 8192 prec195 (by decide) (by decide) pass195

private def prec196 : ℕ := 0x3446333433322233343243324423323325444235443364333643365342435455437325544535433444553444343443553333344435427624434753364343454334323342334332456323473334446235544343365246345553445324352343343424343244523332343452523256634243344443233343432332533344343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196 : vtest9 822123584 256 8192 prec196=true := by decide +kernel
private theorem cert196 : Covers 822123584 826317888 :=
  covers_nine 822123584 256 8192 prec196 (by decide) (by decide) pass196

private def prec197 : ℕ := 0x4445533436534544534433423353434442322343254444364343454345343235363443524543346345424343535644534333534332424632353332745433322523324333344545373343334333334323343223532334663244433333343733524434334233424323432355433333344344426332362344344335332443624364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197 : vtest9 826317888 256 8192 prec197=true := by decide +kernel
private theorem cert197 : Covers 826317888 830512192 :=
  covers_nine 826317888 256 8192 prec197 (by decide) (by decide) pass197

private def prec198 : ℕ := 0x4434523545343333443335344343335353742433344363542542434333333432453444353334353343444343333533232363324556344444445324427336234352333334433335334266456523454232423534436244434533544334452634332433422334445335336454435324335532342672443363433333352234334454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198 : vtest9 830512192 256 8192 prec198=true := by decide +kernel
private theorem cert198 : Covers 830512192 834706496 :=
  covers_nine 830512192 256 8192 prec198 (by decide) (by decide) pass198

private def prec199 : ℕ := 0x43434453444343543335343344434733543263445335443343342233433344233434532332334474343322323354363435224334343534356342333435332333342243243455332334243424654354434443333352563443444235343447443336347284234436543363436464234354233a2343434545633344337433432424
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199 : vtest9 834706496 256 8192 prec199=true := by decide +kernel
private theorem cert199 : Covers 834706496 838900800 :=
  covers_nine 834706496 256 8192 prec199 (by decide) (by decide) pass199

private def prec200 : ℕ := 0x3343343343243554432243323453335434324233532323523364433444442535242543484334565322343345444343354434333322454333324244734334553634333243343253445237336433543434544363453343435353662444335435622234434233434423523324433443445533344324234333624345454323334423
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200 : vtest9 838900800 256 8192 prec200=true := by decide +kernel
private theorem cert200 : Covers 838900800 843095104 :=
  covers_nine 838900800 256 8192 prec200 (by decide) (by decide) pass200

private def prec201 : ℕ := 0x4333233333443323453442544432244244333333643343543434335364434532433333333433332334333372343433533533544442223343345343544333443245344434424433353523543354342424344643334334423632333335334384333334333243343333354223324233344244444464244353224335435433352443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201 : vtest9 843095104 256 8192 prec201=true := by decide +kernel
private theorem cert201 : Covers 843095104 847289408 :=
  covers_nine 843095104 256 8192 prec201 (by decide) (by decide) pass201

private def prec202 : ℕ := 0x3333435443345433236354325524332333343432443633343543335343424348443234634434374365363344334233423244563543435333534455433444255333344445327337535394444335332424253382333542525433454343633464433343234454434434334434433333333264244362443333343464343255554332
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202 : vtest9 847289408 256 8192 prec202=true := by decide +kernel
private theorem cert202 : Covers 847289408 851483712 :=
  covers_nine 847289408 256 8192 prec202 (by decide) (by decide) pass202

private def prec203 : ℕ := 0x6325543335435555444753454443332243337444463563432346436223353264343343243545754563333343332335443344454443235443335343323633425524333544333333632435533324533356244353224342353274243333342433443434433345434236422253353444855334363243424433444433354244334544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203 : vtest9 851483712 256 8192 prec203=true := by decide +kernel
private theorem cert203 : Covers 851483712 855678016 :=
  covers_nine 851483712 256 8192 prec203 (by decide) (by decide) pass203

private def prec204 : ℕ := 0x4433334534262334444642534524334343234344344344324433353634432332853444534334323333233333343454444433434322444432444333233344362324334552234223533333443443252424433234443333233343432534335254543434343443336443333332442433435544333333333344433343344454355353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204 : vtest9 855678016 256 8192 prec204=true := by decide +kernel
private theorem cert204 : Covers 855678016 859872320 :=
  covers_nine 855678016 256 8192 prec204 (by decide) (by decide) pass204

private def prec205 : ℕ := 0x5344434334334356343453324543433334324443436623253345533633235344332344334443233335753544344377325334333422272344335244243324333333433343344354523534342432456434743333443234325342373535443334544335433532352432534233634554554473333333333333333342535343443555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205 : vtest9 859872320 256 8192 prec205=true := by decide +kernel
private theorem cert205 : Covers 859872320 864066624 :=
  covers_nine 859872320 256 8192 prec205 (by decide) (by decide) pass205

private def prec206 : ℕ := 0x3442522744333433333345394333255333534323454333324332433445343455543344433332333463533334243333374363532452524434333334435233424432435233546345344463436634343356433234655243334343233434244364453354484363335343444334333334575334334344323343434324434542333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206 : vtest9 864066624 256 8192 prec206=true := by decide +kernel
private theorem cert206 : Covers 864066624 868260928 :=
  covers_nine 864066624 256 8192 prec206 (by decide) (by decide) pass206

private def prec207 : ℕ := 0x2433354333433336464536434343345343423343533332235325343554235343334333544233433343343333323236344344423456343343423323334245324352433344243534432333463346635433453335335435372524452443535346333523633643534337534233343323445464434464433543335334533433323534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207 : vtest9 868260928 256 8192 prec207=true := by decide +kernel
private theorem cert207 : Covers 868260928 872455232 :=
  covers_nine 868260928 256 8192 prec207 (by decide) (by decide) pass207

private def prec208 : ℕ := 0x4444455344324332344423443332344443338433543442346443343333332563344533344353735433434334224544233534633353353533445323232644343342352333333345533353433332355434344333243443334333364224733333455334343243244334243345432336435434225435453355432463343533345344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208 : vtest9 872455232 256 8192 prec208=true := by decide +kernel
private theorem cert208 : Covers 872455232 876649536 :=
  covers_nine 872455232 256 8192 prec208 (by decide) (by decide) pass208

private def prec209 : ℕ := 0x3342424784334323374333344235335423244543427543455c35344433733733362644333446344453433432233645442434432224423453344334354343542533543343343235234332543354454242323344344544233334444544363333453634264333323534734424332554445343246333633332873343324336225344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209 : vtest9 876649536 256 8192 prec209=true := by decide +kernel
private theorem cert209 : Covers 876649536 880843840 :=
  covers_nine 876649536 256 8192 prec209 (by decide) (by decide) pass209

private def prec210 : ℕ := 0x4242364533344233524323334254344434344333445353344436532434434443244333445333344432254345354642433324434333353544444675432333244343264233343444333633323443353343442443444643444834343324344445444364445335352364424444324243433333358533344452433334243434353335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210 : vtest9 880843840 256 8192 prec210=true := by decide +kernel
private theorem cert210 : Covers 880843840 885038144 :=
  covers_nine 880843840 256 8192 prec210 (by decide) (by decide) pass210

private def prec211 : ℕ := 0x4524433343333444432632445334445242342235335424433333335532643435344343353343333244333532343434463543344633353322433333245534434433434432223333644333444223344253454344433333323324454433446343343834233432344423534433444335533343353344453533442342432242326335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211 : vtest9 885038144 256 8192 prec211=true := by decide +kernel
private theorem cert211 : Covers 885038144 889232448 :=
  covers_nine 885038144 256 8192 prec211 (by decide) (by decide) pass211

private def prec212 : ℕ := 0x4264433424354333343353244353322334333544324454453234243533333332344533333443433323343333444323434335534542455755343534433333433443453333553332233434355446234433443446533254634643462334333446244423333233333432344643333434443525352522443244343454443473532544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212 : vtest9 889232448 256 8192 prec212=true := by decide +kernel
private theorem cert212 : Covers 889232448 893426752 :=
  covers_nine 889232448 256 8192 prec212 (by decide) (by decide) pass212

private def prec213 : ℕ := 0x4334332453622353334435235345325433545333532533234234423372325445444544473333342544333544425445334233443477343442354633623344244433634353333443244363443323343344254433333354444254344233255444332333553342334332353333332422445355234445444352334424325334354344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213 : vtest9 893426752 256 8192 prec213=true := by decide +kernel
private theorem cert213 : Covers 893426752 897621056 :=
  covers_nine 893426752 256 8192 prec213 (by decide) (by decide) pass213

private def prec214 : ℕ := 0x3343234443433553334342244333374434446343243333354534224435553433446432344644343354535443233343584524254243333533333233235433634334732533333453325532433454553433544235533533332265453533343672423244337452253554353542445433334343285223372332335433444245433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214 : vtest9 897621056 256 8192 prec214=true := by decide +kernel
private theorem cert214 : Covers 897621056 901815360 :=
  covers_nine 897621056 256 8192 prec214 (by decide) (by decide) pass214

private def prec215 : ℕ := 0x4445532444343423337533556343443243734644333343743435444466442332433242273455323544332333434343734533434536325243344434336444443344433262433465533244453343347333433334443343534373334323343543355423343234343535344354323444335443343333444443454435233343343235
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215 : vtest9 901815360 256 8192 prec215=true := by decide +kernel
private theorem cert215 : Covers 901815360 906009664 :=
  covers_nine 901815360 256 8192 prec215 (by decide) (by decide) pass215

private def prec216 : ℕ := 0x7544333433425425434344436433243934423234534543734345343434344447343335353344933434633325443433233246425344523443243343333233324476333323443323333443343432333334243334353644433433354533443453433353243353234343423233335333443333355632244453342424433533345533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216 : vtest9 906009664 256 8192 prec216=true := by decide +kernel
private theorem cert216 : Covers 906009664 910203968 :=
  covers_nine 906009664 256 8192 prec216 (by decide) (by decide) pass216

private def prec217 : ℕ := 0x7453423553422425232333334435444666546552433344364542333324533443334355533332334334343433323445644333443554424544343435335423333343433234245334333333525373575453633443345244344433353343244433554322443435733333323634333458333535333323343544454434444342336434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217 : vtest9 910203968 256 8192 prec217=true := by decide +kernel
private theorem cert217 : Covers 910203968 914398272 :=
  covers_nine 910203968 256 8192 prec217 (by decide) (by decide) pass217

private def prec218 : ℕ := 0x4433344333433443354353333334542334353624633434324335424333342334432543423243432424456464423434353343335433444554243444462425335333434253333444553333433435335333545424333435293442543353334244334327353543223352233524433544634232433246442344344333623354443434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218 : vtest9 914398272 256 8192 prec218=true := by decide +kernel
private theorem cert218 : Covers 914398272 918592576 :=
  covers_nine 914398272 256 8192 prec218 (by decide) (by decide) pass218

private def prec219 : ℕ := 0x5352646364243335244442444442543644433732334344483547333343532354463333534243433223233532433544353443644354333333432334343436232643443592454454333234453433422545454424333432233334353453332434443343454233555846432456533234534442234432554354433333255547343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219 : vtest9 918592576 256 8192 prec219=true := by decide +kernel
private theorem cert219 : Covers 918592576 922786880 :=
  covers_nine 918592576 256 8192 prec219 (by decide) (by decide) pass219

private def prec220 : ℕ := 0x3433254554334242333634533243343443744354434243244333452734333233644452542453333443334434533443323625532335435543334535524333542355345443343435632354334223423334333237265535442343335345434442346545343444533324533323334234433523454543435634233244353335344344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220 : vtest9 922786880 256 8192 prec220=true := by decide +kernel
private theorem cert220 : Covers 922786880 926981184 :=
  covers_nine 922786880 256 8192 prec220 (by decide) (by decide) pass220

private def prec221 : ℕ := 0x4334245433233256434442343332674332424332644433422432534342333434335343355433342442543345533344245546524343533522534434452335443355343544353444333433322433233334333333353433334544244534443543433333443322444333453554244433445344333363373633443433335344453422
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221 : vtest9 926981184 256 8192 prec221=true := by decide +kernel
private theorem cert221 : Covers 926981184 931175488 :=
  covers_nine 926981184 256 8192 prec221 (by decide) (by decide) pass221

private def prec222 : ℕ := 0x4523332453443525535455543643333343333524435534224444534353343342343463435533343534534345334354455453353543334354453443334233333533433333643443444532546353243333234345333534443423543563333342334342422324344435334534233334355362264343332625355345433434737445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222 : vtest9 931175488 256 8192 prec222=true := by decide +kernel
private theorem cert222 : Covers 931175488 935369792 :=
  covers_nine 931175488 256 8192 prec222 (by decide) (by decide) pass222

private def prec223 : ℕ := 0x6333243565457443344343434434332443433342353433354324442433342335343333223232364436343622332524333334343353653333235324333535333443433436333343253343544344244443342343334253564433344436333364443244643342433444334322342234323335343454347343343453654546234433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223 : vtest9 935369792 256 8192 prec223=true := by decide +kernel
private theorem cert223 : Covers 935369792 939564096 :=
  covers_nine 935369792 256 8192 prec223 (by decide) (by decide) pass223

private def prec224 : ℕ := 0x3333254436432445334335353534333433323334355243362535254344433233335634334433434633733344443463354242636432243223243345444354334443534234432433346332443345433344442363444454344354433432433246453655625334323342433434352232433343633343343433333343344343533435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224 : vtest9 939564096 256 8192 prec224=true := by decide +kernel
private theorem cert224 : Covers 939564096 943758400 :=
  covers_nine 939564096 256 8192 prec224 (by decide) (by decide) pass224

private def prec225 : ℕ := 0x7346323342335533444546322333426333323264333345443443324643344253335472644445323344553643333564422535235234543323343344342333352342433335633333333444543334534543334333353444333444443434443342236433433233432335343536443262342443552535433324325533524233234333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225 : vtest9 943758400 256 8192 prec225=true := by decide +kernel
private theorem cert225 : Covers 943758400 947952704 :=
  covers_nine 943758400 256 8192 prec225 (by decide) (by decide) pass225

private def prec226 : ℕ := 0x5353633442244473344343363363535234443423433258425443543554354444546483443422343335383346433444552455434444333334354244545434443434434325543533333424336444255324435337453444493325435433234444524333544335323344433424453543523346444433453444434534432336434345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226 : vtest9 947952704 256 8192 prec226=true := by decide +kernel
private theorem cert226 : Covers 947952704 952147008 :=
  covers_nine 947952704 256 8192 prec226 (by decide) (by decide) pass226

private def prec227 : ℕ := 0x4432343333324523364632325328442344342435526234456245424432335332725344634334453434334333435344244343423343353233544333332433435443644354234333435456433223532424435634454343744333523445434443534534544552524233344323343434443534533443243624323334443343335442
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227 : vtest9 952147008 256 8192 prec227=true := by decide +kernel
private theorem cert227 : Covers 952147008 956341312 :=
  covers_nine 952147008 256 8192 prec227 (by decide) (by decide) pass227

private def prec228 : ℕ := 0x36643542444433333334432434345454334334345353434343333333534334433332232445243323344244345343344433343244445432353324334332233553234344433351534334555564342253434544427324335637436344543246354443546453443433333422444334344445334444353535535443a3443244322322
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228 : vtest9 956341312 256 8192 prec228=true := by decide +kernel
private theorem cert228 : Covers 956341312 960535616 :=
  covers_nine 956341312 256 8192 prec228 (by decide) (by decide) pass228

private def prec229 : ℕ := 0x2432634545336353423333633442243433435243544256344535434332444345454464423425433344325426234344334424435243443538545534346335436543357644436333434534333323334345533443242545542452353333234422345633334435243334333434564332362453432353244433443363423353444354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229 : vtest9 960535616 256 8192 prec229=true := by decide +kernel
private theorem cert229 : Covers 960535616 964729920 :=
  covers_nine 960535616 256 8192 prec229 (by decide) (by decide) pass229

private def prec230 : ℕ := 0x4442453233363233642564753434233534343636443585323444534434333343362543436344625444533344443433344443343344325653423733433533433533334233443443333532333333335464333343434335244433224342434464364333533553323343553443543534334344244333446334344333324334543234
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230 : vtest9 964729920 256 8192 prec230=true := by decide +kernel
private theorem cert230 : Covers 964729920 968924224 :=
  covers_nine 964729920 256 8192 prec230 (by decide) (by decide) pass230

private def prec231 : ℕ := 0x4333443333443533445253433535353323435236433334534334333342332323442254234244333433433434443363343444723444344334333355352344555323362444234456353334373473324243347443443532242322433332844343534333345333655432444342424343465633435525334433432444353534353533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231 : vtest9 968924224 256 8192 prec231=true := by decide +kernel
private theorem cert231 : Covers 968924224 973118528 :=
  covers_nine 968924224 256 8192 prec231 (by decide) (by decide) pass231

private def prec232 : ℕ := 0x3335346343434333543473332254545533343554444434433334543333534424433564443564543333442343463343343344243223454323424624458333434243235532333234443625225223233344323335433443343325553533536243433334334234453445236344343332443324426643342234533643343353544433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232 : vtest9 973118528 256 8192 prec232=true := by decide +kernel
private theorem cert232 : Covers 973118528 977312832 :=
  covers_nine 973118528 256 8192 prec232 (by decide) (by decide) pass232

private def prec233 : ℕ := 0x3544333344335344333333333244343543623433333365432453533336433445353334434532244444454434235343343322343525343333354344543332353364343352235543434433333362223643342243323333332334253435324443345463334335433335345345333327433554333334334344325344223333475432
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233 : vtest9 977312832 256 8192 prec233=true := by decide +kernel
private theorem cert233 : Covers 977312832 981507136 :=
  covers_nine 977312832 256 8192 prec233 (by decide) (by decide) pass233

private def prec234 : ℕ := 0x3342453344444334423735424345323243334322435445353533343336333233743342443443433533433445435333424355355336345543455334544334353635445354343235343433634533434434437473353344133434423444354343433545533436433433234433474233233543354334344433332434443344333444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234 : vtest9 981507136 256 8192 prec234=true := by decide +kernel
private theorem cert234 : Covers 981507136 985701440 :=
  covers_nine 981507136 256 8192 prec234 (by decide) (by decide) pass234

private def prec235 : ℕ := 0x4434333433323342433433324353443432443443443333333343242642434434344353534437533334434334442343352345343323433334434744524654344255442343345444553332345454333555624335334433436333323333333563443343337234355343533423365344432526424335332423536343333352263333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235 : vtest9 985701440 256 8192 prec235=true := by decide +kernel
private theorem cert235 : Covers 985701440 989895744 :=
  covers_nine 985701440 256 8192 prec235 (by decide) (by decide) pass235

private def prec236 : ℕ := 0x3652343332435342333443333434444434424434343433454234337334642333433534234336333542444334332454334455342364333434423433356345332334683343335363343343362333345337255643454333553436556333453353333333354435443245344465463433344333335333734245633332363433544433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236 : vtest9 989895744 256 8192 prec236=true := by decide +kernel
private theorem cert236 : Covers 989895744 994090048 :=
  covers_nine 989895744 256 8192 prec236 (by decide) (by decide) pass236

private def prec237 : ℕ := 0x4234455433434334542342444355334344262354343254343344543465344435343233335445423424444443354252243443233543443222442435342434433534452453344435232444363342433553244443344233664324243364244544333334453433453333345234333344852333325436333223524332443342333354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237 : vtest9 994090048 256 8192 prec237=true := by decide +kernel
private theorem cert237 : Covers 994090048 998284352 :=
  covers_nine 994090048 256 8192 prec237 (by decide) (by decide) pass237

private def prec238 : ℕ := 0x3322368245434353342434444334453333343434334454442243433243243534533424432435434423353344353242333345334444333654
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass238 : vtest9 998284352 112 8192 prec238=true := by decide +kernel
private theorem cert238 : Covers 998284352 1000119360 :=
  covers_nine 998284352 112 8192 prec238 (by decide) (by decide) pass238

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

end NineDigits

theorem OMA.solution : OMA.R_oeis_a131613_R1.H1 := by
  intro k lo hi
  exact NineDigits.region40000_1000119360 k lo (by omega)
