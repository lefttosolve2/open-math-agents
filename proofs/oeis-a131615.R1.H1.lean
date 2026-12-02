import OMAReductions.R_oeis_a131615_R1

/-!
# Decimal digit 7 in the first billion powers of 3

The packed BCD arithmetic, soundness proof, and interval composition are taken from
@TerryFYL's digit-nine checker in upstream PR #142552 (commit
2c36011962805f5f36180daf52ca2eb88af2acac), via @woud420's digit-eight
adaptation in PR #164307. A decimal digit is seven exactly when all three low bits are set.
The lemma `hits_cons` proves this detector, and each certificate recomputes
the actual power residues in the kernel. Each hexadecimal digit selects a verified precision from a sixteen-entry table.
-/

namespace DecimalHigh
/-- High bit of each packed digit whose value plus the bias is seven. -/
def high (bias unit x : ℕ) : ℕ :=
  ((x + (bias + 1)*unit) ^^^ (x + bias*unit)) &&& (8*unit)

theorem high_cons (bias u A b : ℕ) (hq : bias ≤ 2) (hb : b < 10) :
    high bias (16*u+1) (16*A+b) =
      16*high bias u A + 8*(if b+bias=7 then 1 else 0) := by
  have e (k : ℕ) : 16*A+b+k*(16*u+1) = 16*(A+k*u)+(b+k) := by ring
  have eu : 8*(16*u+1)=16*(8*u)+8 := by ring
  have sh (v w : ℕ) (hw : w < 16) : (16*v+w) >>> 4 = v := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have low (v w : ℕ) (hw : w < 16) : (16*v+w)%16=w := by omega
  let val := high bias (16*u+1) (16*A+b)
  have hi : val >>> 4 = high bias u A := by
    dsimp [val,high]
    rw [e,e,eu,Nat.shiftRight_and_distrib,Nat.shiftRight_xor_distrib,
      sh _ _ (by omega),sh _ _ (by omega),sh _ _ (by decide)]
  have lo : val%16=8*(if b+bias=7 then 1 else 0) := by
    change (_ &&& _) % 2^4 = _
    rw [Nat.and_mod_two_pow,Nat.xor_mod_two_pow,e,e,eu]
    change (((16*(A+(bias+1)*u)+(b+(bias+1)))%16 ^^^
      (16*(A+bias*u)+(b+bias))%16) &&& (16*(8*u)+8)%16) = _
    rw [low _ _ (by omega),low _ _ (by omega),low _ _ (by decide)]
    interval_cases bias <;> interval_cases b <;> decide
  rw [Nat.shiftRight_eq_div_pow] at hi
  have eq := Nat.mod_add_div val 16
  change val = _
  omega

theorem mask_scaled (a b : ℕ) : (8*a) &&& (8*b) = 8*(a &&& b) := by
  have e (x : ℕ) : x <<< 3 = 8*x := by rw [Nat.shiftLeft_eq]; omega
  simpa only [e] using (Nat.shiftLeft_and_distrib (a:=a) (b:=b) (i:=3)).symm

/-- One final comparison certifies every member of a conjunction of lane masks. -/
theorem guard_all (a b g : ℕ) : (a &&& b) &&& g = g ↔
    a &&& g = g ∧ b &&& g = g := by
  constructor
  · intro h
    constructor
    · calc
        a &&& g = a &&& ((a &&& b) &&& g) := congrArg (a &&& ·) h.symm
        _ = (a &&& b) &&& g := by simp only [←Nat.and_assoc,Nat.and_self]
        _ = g := h
    · have swapped : (b &&& a) &&& g = g := by simpa only [Nat.and_comm b a] using h
      calc
        b &&& g = b &&& ((b &&& a) &&& g) := congrArg (b &&& ·) swapped.symm
        _ = (b &&& a) &&& g := by simp only [←Nat.and_assoc,Nat.and_self]
        _ = g := swapped
  · intro ⟨ha,hb⟩
    rw [Nat.and_assoc,hb,ha]

end DecimalHigh



namespace SevenDigits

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

end SevenDigits

namespace SevenDigits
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
end SevenDigits

namespace SevenDigits

def hits (u x : ℕ) := ((x &&& (x>>>1)) &&& (x>>>2)) &&& u
def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=7 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb:b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=7 then 1 else 0 := by
  let x := 16 * A + b
  have hx : x >>> 4 = A := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have mid (n : ℕ) : (x >>> n) >>> 4 = A >>> n := by
    rw [←hx, ←Nat.shiftRight_add, ←Nat.shiftRight_add, Nat.add_comm]
  have h0 : x % 2 = b % 2 := by dsimp [x]; omega
  have h1 : (x >>> 1) % 2 = b / 2 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have h2 : (x >>> 2) % 2 = b / 4 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have lo : ((x &&& (x >>> 1)) &&& (x >>> 2)) % 2 = if b = 7 then 1 else 0 := by
    change ((x &&& (x >>> 1)) &&& (x >>> 2)) % 2^1 = _
    rw [Nat.and_mod_two_pow, Nat.and_mod_two_pow]
    change ((x%2 &&& ((x>>>1)%2)) &&& ((x>>>2)%2)) = _
    rw [h0, h1, h2]
    interval_cases b <;> decide
  change ((x &&& (x>>>1)) &&& (x>>>2)) &&& (16*u+1) = _
  rw [split_and, Nat.shiftRight_and_distrib, Nat.shiftRight_and_distrib, mid, mid, hx, lo]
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
    ∃ j<d, a/10^j%10=7 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=7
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
    ∀ a ∈ xs, ∃ j<d, a/10^j%10=7 := by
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

end SevenDigits

namespace SevenDigits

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
    (((((x &&& (x>>>1) &&& (x>>>2)) &&& u) + mask) &&& guard) == guard) &&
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

end SevenDigits

namespace SevenDigits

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
end SevenDigits

namespace SevenDigits

theorem plusFast_eq (d n a b : ℕ) : plusFast (sizeU d n) (keep d n) a b=addPack d n a b := by
  simp only [plusFast,forceN_eq,addPack,raw,flags,Nat.add_zero]

theorem sweep_sound (d t : ℕ) (xs : List ℕ)
    (pass : sweep (sizeU d xs.length) (keep d xs.length) (guards d xs.length) t (pack d xs)=true) :
    ∀ l<t, ∀ a ∈ xs, ∃ j<d, (3^l*a)/10^j%10=7 := by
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
    ∃ j < 3*groups, (3^k)/10^j%10=7 := by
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

end SevenDigits

namespace SevenDigits

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=7 := by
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

end SevenDigits

namespace SevenDigits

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

end SevenDigits

namespace SevenDigits

def vg (codes : ℕ) := min 68 ((0x44302a2725232221201f1e1d1c1b1a19 >>> (8*(codes%16)))%256)
def vd (codes : ℕ) := 3*vg codes

def vword (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d =>
    (vword f n (c/16) <<< (4*(d+1))) + f d

def vseed (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^204) fun q =>
    (vseed jump n (c/16) q <<< (4*(vd c+1))) + enc3 (vg c) r

def vtest (start W T codes : ℕ) : Bool :=
  forceN (vword (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (vword (fun d => 16^d-1) W codes) fun mask =>
  forceN (vword (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^204) 32 3 T) fun jump =>
  forceN (modular (10^204) 32 3 start) fun r =>
  forceN (vseed jump W codes r) fun x =>
    sweep u mask guard T x
end SevenDigits

namespace SevenDigits

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=7 := by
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
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (3^l*p.2)/10^j%10=7 := by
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
    vseed (3^T%10^204) n c (3^a%10^204) = vpack (vrows T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    simp only [vseed,forceN_eq,←Nat.mul_mod,←pow_add,ih,vrows,vpack,enc3_spec,Nat.shiftLeft_eq]
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have bound : vd c≤204 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^204 := pow_dvd_pow 10 bound
    have enc : encode (vd c) (3^a%10^204)=encode (vd c) (3^a) := by
      rw [←encode_mod (vd c) (3^a%10^204),Nat.mod_mod_of_dvd _ dvd,encode_mod]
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
    ∃ j, (3^k)/10^j%10=7 := by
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

end SevenDigits

namespace SevenDigits

def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard count : ℕ) : ℕ → Bool :=
  forceN (8*u) fun um => forceN (8*mask) fun m => forceN (8*guard) fun g =>
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ next x => ((((((x+u) ^^^ x) &&& um)+m) &&& g) == g) &&
        (let z := 15*x; next ((z-6*f9 u x z) &&& mask))) count

theorem sweep9_succ (u mask guard t x : ℕ) :
    sweep9 u mask guard (t+1) x =
      ((((DecimalHigh.high 0 u x + 8*mask) &&& (8*guard)) == 8*guard) &&
        (let z := 15*x; sweep9 u mask guard t ((z-6*f9 u x z) &&& mask))) := by
  simp only [sweep9,forceN_eq,DecimalHigh.high,show (0:ℕ)+1=1 by decide,
    Nat.zero_mul,Nat.add_zero,Nat.one_mul] <;> rfl

def seed9 (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^204) fun q =>
    (seed9 jump n (c/16) q <<< (8*(vd c+1))) +
    (enc3 (vg c) ((3*r)%10^204) <<< (4*(vd c+1))) + enc3 (vg c) r

def word9 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d => forceN (f d) fun v =>
    (word9 f n (c/16) <<< (8*(d+1))) + (v <<< (4*(d+1))) + v

def vtest9 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^204) 32 3 (2*T)) fun jump =>
  forceN (modular (10^204) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep9 u mask guard T x

def stride9 (u m x : ℕ) : ℕ :=
  let z := 15*x
  (z-6*f9 u x z) &&& m

def witnessMask (u hu hm x : ℕ) : ℕ := (((x+u) ^^^ x) &&& hu) + hm

theorem witnessMask_eq (u m x : ℕ) :
    witnessMask u (8*u) (8*m) x = DecimalHigh.high 0 u x + 8*m := by
  simp only [witnessMask,DecimalHigh.high,show (0:ℕ)+1=1 by decide,
    Nat.zero_mul,Nat.add_zero,Nat.one_mul] <;> rfl

def span (u m hu hm hg : ℕ) (next : ℕ → Bool) (x0 : ℕ) : Bool :=
  let x1 := stride9 u m x0
  let x2 := stride9 u m x1
  let x3 := stride9 u m x2
  let x4 := stride9 u m x3
  ((witnessMask u hu hm x0 &&& witnessMask u hu hm x1 &&& witnessMask u hu hm x2 &&& witnessMask u hu hm x3 &&& hg) == hg) && next x4

def grouped (u m g count : ℕ) : ℕ → Bool :=
  forceN (8*u) fun hu => forceN (8*m) fun hm => forceN (8*g) fun hg =>
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ next => span u m hu hm hg next) count

theorem span_sound (u m g t x : ℕ) (next : ℕ → Bool)
    (hn : ∀ y, next y = true → sweep9 u m g t y = true)
    (h : span u m (8*u) (8*m) (8*g) next x = true) :
    sweep9 u m g (t+4) x = true := by
  simp only [span,Bool.and_eq_true,beq_iff_eq,DecimalHigh.guard_all,witnessMask_eq] at h
  change sweep9 u m g (t+1+1+1+1) x = true
  simp only [sweep9_succ,Bool.and_eq_true,beq_iff_eq]
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,hn _ h.2⟩

theorem grouped_sound (u m g n x : ℕ) (h : grouped u m g n x = true) :
    sweep9 u m g (4*n) x = true := by
  induction n generalizing x with
  | zero => simp only [Nat.mul_zero,sweep9,forceN_eq]; rfl
  | succ n ih =>
    have h' : span u m (8*u) (8*m) (8*g) (grouped u m g n) x = true := by
      simpa only [grouped,forceN_eq] using h
    rw [Nat.mul_succ]
    exact span_sound u m g (4*n) x _ ih h'

def vtestGroup (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^204) 32 3 (2*T)) fun jump =>
  forceN (modular (10^204) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => grouped u mask guard (T/4) x


theorem vtest_group_sound (a w t c : ℕ) (ht : t%4=0) (h : vtestGroup a w t c = true) :
    vtest9 a w t c = true := by
  simp only [vtestGroup,forceN_eq] at h
  simp only [vtest9,forceN_eq]
  have result := grouped_sound _ _ _ _ _ h
  simpa only [show 4*(t/4)=t by omega] using result

end SevenDigits

namespace SevenDigits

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

end SevenDigits

namespace SevenDigits


theorem high_chunk (d u A a : ℕ) :
    DecimalHigh.high 0 (16^d*u+ones d) (16^d*A+encode d a) =
      16^d*DecimalHigh.high 0 u A+8*marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have pivot (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ]; ring
    have eqd (b : ℕ) : b+0=7 ↔ b=7 := by omega
    simp only [ones,encode,marks]
    rw [pivot,pivot,DecimalHigh.high_cons _ _ _ _ (by decide) (Nat.mod_lt _ (by decide)),ih,pow_succ]
    simp only [eqd]
    ring

theorem high_packed (xs : Lanes) : DecimalHigh.high 0 (vunits xs) (vpack xs) =
    8*hits (vunits xs) (vpack xs) := by
  induction xs with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨d,a⟩ := hd
    have bound := Nat.mod_lt a (by positivity : 0<10^d)
    have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
    simp only [vunits,vpack,lane]
    rw [ha,high_chunk,hits_chunk,ih]
    ring

theorem vsweep9_sound (t : ℕ) (xs : Lanes)
    (pass : sweep9 (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=7 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep9_succ,Bool.and_eq_true,beq_iff_eq] at pass
    rw [high_packed,←Nat.mul_add,DecimalHigh.mask_scaled] at pass
    have tagOk := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) pass.1
    have step : (15*vpack xs-6*f9 (vunits xs) (vpack xs) (15*vpack xs)) &&& vmask xs = vpack (vscale 9 xs) := by
      simpa only [raw9,Nat.add_zero] using vnine xs
    rw [step] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs tagOk p hp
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
    seed9 (3^(2*T)%10^204) n c (3^a%10^204)=vpack (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have bound : vd c≤204 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^204 := pow_dvd_pow 10 bound
    have enc (e : ℕ) : enc3 (vg c) (3^e%10^204)=encode (vd c) (3^e) := by
      rw [enc3_spec];change encode (vd c) _=_
      rw [←encode_mod (vd c) (3^e%10^204),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    have succ3 : (3*(3^a%10^204))%10^204=3^(a+1)%10^204 := by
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
    ∃ j, (3^k)/10^j%10=7 := by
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
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=7 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

end SevenDigits

namespace SevenDigits
private lemma nd (j : ℕ) : ∀ x : ℕ, 7 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 7 := by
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
  ∀ k : ℕ, lo ≤ k → k < hi → 7 ∈ Nat.digits 10 (3^k)

theorem covers_seven (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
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




def threeNibbles (x : ℕ) := x + 6*(x/10) + 96*(x/100)

theorem threeNibbles_eq (r : ℕ) :
    threeNibbles (r%1000) = r%10 + 16*((r/10)%10) + 256*((r/100)%10) := by
  simp only [threeNibbles]
  omega

theorem enc3_step (n r : ℕ) :
    enc3 (n+1) r = (enc3 n (r/1000) <<< 12) + threeNibbles (r%1000) := by
  simp only [enc3,forceN_eq,threeNibbles_eq]

def twelveNibbles (t : ℕ) :=
  threeNibbles (t%1000) + 4096*(threeNibbles ((t/1000)%1000) +
  4096*(threeNibbles ((t/1000000)%1000) + 4096*threeNibbles (t/1000000000)))

theorem enc3_four (n r : ℕ) :
    enc3 (n+4) r = (enc3 n (r/1000000000000) <<< 48) + twelveNibbles (r%1000000000000) := by
  change enc3 (n+1+1+1+1) r = _
  rw [enc3_step,enc3_step,enc3_step,enc3_step]
  simp only [Nat.div_div_eq_div_mul,Nat.shiftLeft_eq,twelveNibbles]
  norm_num1
  have e0 : (r%1000000000000)%1000 = r%1000 := by omega
  have e1 : (r%1000000000000/1000)%1000 = (r/1000)%1000 := by omega
  have e2 : (r%1000000000000/1000000)%1000 = (r/1000000)%1000 := by omega
  have e3 : r%1000000000000/1000000000 = (r/1000000000)%1000 := by omega
  rw [e0,e1,e2,e3]
  ring

def encodeGroups (tail n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (enc3 tail)
    (fun _ next r => (next (r/1000000000000) <<< 48) + twelveNibbles (r%1000000000000)) n

theorem encodeGroups_eq (tail n r : ℕ) : encodeGroups tail n r = enc3 (tail+4*n) r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change (encodeGroups tail n (r/1000000000000) <<< 48)+_ = _
    rw [ih,show tail+4*(n+1)=tail+4*n+4 by omega,enc3_four]

def fastEncode (g r : ℕ) := encodeGroups (g%4) (g/4) r

theorem fastEncode_eq (g r : ℕ) : fastEncode g r = enc3 g r := by
  simp only [fastEncode,encodeGroups_eq,Nat.mod_add_div]

def seedGroups (jump n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ next c r => (next (c/16) ((r*jump)%10^204) <<< (8*(vd c+1))) +
      (fastEncode (vg c) ((3*r)%10^204) <<< (4*(vd c+1))) + fastEncode (vg c) r) n

theorem seedGroups_eq (jump n c r : ℕ) : seedGroups jump n c r = seed9 jump n c r := by
  induction n generalizing c r with
  | zero => rfl
  | succ n ih =>
    change (seedGroups jump n (c/16) ((r*jump)%10^204) <<< (8*(vd c+1))) +
      (fastEncode (vg c) ((3*r)%10^204) <<< (4*(vd c+1))) + fastEncode (vg c) r = _
    rw [ih]
    simp only [seed9,forceN_eq,fastEncode_eq]



def layoutNibbles : Lanes → ℕ
  | [] => 0
  | (d,_) :: xs => (d+1) + layoutNibbles xs

theorem layout_units (xs : Lanes) : vunits xs = ones (layoutNibbles xs) := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨d,a⟩ := hd
    simp only [vunits,layoutNibbles,lane,ih,ones_add]

theorem layout_bits (xs : Lanes) : vmask xs + 15*vguards xs + 1 = 16^(layoutNibbles xs) := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨d,a⟩ := hd
    have pos : 0 < 16^d := by positivity
    have low : 16^d-1+15*16^d+1 = lane d := by
      simp only [lane,pow_succ]
      omega
    simp only [vmask,vguards,layoutNibbles,pow_add]
    change lane d*vmask xs+(16^d-1)+15*(lane d*vguards xs+16^d)+1 = lane d * _
    calc
      _ = lane d*(vmask xs+15*vguards xs)+(16^d-1+15*16^d+1) := by ring
      _ = lane d*(vmask xs+15*vguards xs+1) := by rw [low]; ring
      _ = _ := by rw [ih]

def precisionNibbles (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ next c => 2*(vd c+1)+next (c/16)) n

theorem precisionNibbles_eq (a t n c : ℕ) :
    precisionNibbles n c = layoutNibbles (rows9 t n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    change 2*(vd c+1)+precisionNibbles n (c/16) =
      vd c+1+(vd c+1+layoutNibbles (rows9 t n (c/16) (a+2*t)))
    rw [ih (a+2*t) (c/16)]
    omega

def allBits (n c : ℕ) := (1 <<< (4*precisionNibbles n c))-1

theorem allBits_eq (a t n c : ℕ) :
    allBits n c = 16^(layoutNibbles (rows9 t n c a))-1 := by
  simp only [allBits,Nat.shiftLeft_eq,Nat.one_mul,precisionNibbles_eq a t n c]
  rw [pow_mul]; rfl

theorem packed_masks (n c : ℕ) :
    (allBits n c)/15 = word9 (fun d => (16^(d+1)-1)/15) n c ∧
    allBits n c - 15*word9 (fun d => 16^d) n c = word9 (fun d => 16^d-1) n c := by
  obtain ⟨hu,hm,hg⟩ := word9_spec 0 0 n c
  rw [hu,hm,hg,allBits_eq 0 0,layout_units,ones_geom]
  constructor
  · exact geom_closed 16 _ (by decide)
  · have h := layout_bits (rows9 0 n c 0)
    omega

def testFastLayout (start W T codes : ℕ) : Bool :=
  forceN (allBits W codes) fun bits =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (bits/15) fun u =>
  forceN (bits-15*guard) fun mask =>
  forceN (modular (10^204) 32 3 (2*T)) fun jump =>
  forceN (modular (10^204) 32 3 start) fun r =>
  forceN (seedGroups jump W codes r) fun x => grouped u mask guard (T/4) x

theorem testFastLayout_eq (a w t c : ℕ) : testFastLayout a w t c = vtestGroup a w t c := by
  simp only [testFastLayout,vtestGroup,forceN_eq,seedGroups_eq,(packed_masks w c).1,(packed_masks w c).2]


private theorem checkedLeaf (a w c : ℕ) (ha : a < 2^32) (pass : testFastLayout a w 4096 c = true) :
    Covers a (a+w*(2*4096)) :=
  covers_seven a w 4096 c ha (by decide) (vtest_group_sound _ _ _ _ (by decide) (by simpa only [testFastLayout_eq] using pass))
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem part0 : Covers 40000 499162176 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 40000 256 0x522025a2036621474a7167c534049524565741316910847654c140437ab277b34574344b682360a716435a59635501c2c4664b51344a421733647988513a295dc5931546446bba3213672107f728570473448779a645074849322e715530c1c072b7253355121666115b22b4201c9b4395c852202bbbb83723b4d3263386f168 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 2137152 256 0x753037c3062027408894539553034397745a21a14699530755441985963274d35419355b26677b0d3c988273c79729151e2869636cb32543160375561835313b618964d23321d9873541695552adf586994315e1c2a45716816444673256eb515556c05044557078437644b2183a885654899639628a4a223946287914415c58 (by decide) (by decide +kernel))
                  (checkedLeaf 4234304 256 0x30097a4748599626a40926884442755244668962242678458085563344505443374238779d44a37a66b02497417395563393325510c50a76c51599768b31713b38805259549354d43464178c4a51c64719046b2e8d4b14955c41b07b4623934122769b7a4b75d24885bc2b42b23684b77d067659034aa8553590390667714444 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 6331456 256 0x33c6526ba8e556cdca31c93a6583b45b8ca820258b20b453715b91228d286267b84685482860305059534116b4101703521857c2be76d753a1054625703707284ad59305285533c852473640388a21267556463887c397730119417bc85365124d64a247283610d4a60b204743a03933746484f3c29732318459c94644097265 (by decide) (by decide +kernel))
                  (checkedLeaf 8428608 256 0x55478a22bc845949548a73125697cc984354b5730587c8b8023651d46c390b93877e5331513761886502c2c54651a54b2443aa67d35266b66917867a63472a33c224602320707db3409e30455c3d730e827b770b7926503283b34310532a355467863940b52a1b88912024ac54832b0506d7a785eacd90173695a1b524441462 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 10525760 256 0xb650334606c2245863bb625254765441125716082a3657531a441780486b664459123335a11443557136461741a03b94b4220cb859b303a53712be8b55164762b33954158dc07b6a042339172b6d2c652003333436b3a4e30120ec6da2939d9dc3455273345551378a0915b702794396a0ad27c51034340cd2668641b2186962 (by decide) (by decide +kernel))
                  (checkedLeaf 12622912 256 0x525d5d62b4ce24322b677a6443169b6716c484c5be79975945267c54136a1b0531792456436d5b57985706323539bc1361915437441218d47381732973294c48c70746037ac46c5426a4573856671abb2624813156c659a432421836c731b9342244777480b221c322508bba5272855345a3637209542b483c2644467b5d103b (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 14720064 256 0xc47227366ec2135650a51121335855173676a3269447543a526b818158c0234cf61368538466066d33b655585754b304650606a5b97498c32b34485c22647cd68d5a5995a0886c3b492a3912330507403984904537326859839228a0c306428540863b133ea6662b14342754d64c8b45768284b515a423d41061737dd2c13da7 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 16817216 256 0x3843a6ac823460649a6b2150b603db73e2241436b3524364512b5b9b44760032130d37a41d0151c9558e3a77c74338d671c02426584138366704a71dc65407c56b337c4362504909753161505684b11423046670260963adc453756873659e74335764b538b153e278019026b90b5115384267027060b18557ad32447b575a38 (by decide) (by decide +kernel))
                  (checkedLeaf 18914368 256 0x2c4536dc5340cc4379c214550310c456675563063e8532347828164070445804d1a337b123846205a23814583147232445028436b62d61d5d427c2b5905b637857575332854b9b591317549164264453a3032b434475ecb24538590a01d79b670256832380640022d59932732515534529396d5c47093b840346a2eb44531358 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 21011520 256 0x69979229154319b354b383263326d746b248127469444572b3261b037148156a916a173573242973d895d63231822a5639371e26eb770966340445763211c684b9813221c35af145348584183b882bb3a37905951987679413430277594693476b48366c0641bb178044584c15c4484a550332015854847603e7505a6e62b576 (by decide) (by decide +kernel))
                  (checkedLeaf 23108672 256 0x25123349782a1485681b0329748b06b5464b6453c864531250c777c41d04533446a894132862414bdd68713d7a81464566344643589947482b6c280349615454560794a3d32752546b1452225115b4d55257261271482784952183624745335880ba54643b552604362034358402f394447f54298346862a96db3c2541355f38 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 25205824 256 0x422293e33a2214bc6c121868556c4a9c7c73875b25349bc043876734307e67ac85786442286160785625231355b440b476756470144955bed370b935793285433c2119a27422684516678085439435a459528c48515b567a7a5654b75341b2451b27461206363763c08913127d5045d6263413704172724422c94254368b7310 (by decide) (by decide +kernel))
                  (checkedLeaf 27302976 256 0x3cc178164b6780847563643445003f45d3120807d26609b89317534c5394e6b715b3547e53362b992265383c4b305ec543123b3951818966724a6235668c262923152532714d408b122628b21a4a661953d3a526841c8143511c53483385d3b91504d5773a6765712433226474b663202a033d54d492e95609d635d39a985a3b (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 29400128 256 0x79b7066b343864bc4649395346413203d46092568615378652d9954b493118251580802c74190836613406135929b362662e57892bac99542237210568db197394b58b7185192968582441c214f5ae377644287331276398754351453214479c4218a56a6a96858b4276972968537a48bb7878234780d46446e8517e4b84264c (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 31497280 256 0x844269a470a70a14757825c5573808c44539c321612832d84944143334652437484274b1c746036a555a35972643676d05538070936bb329680427ba06743241522266202b1b912455224a421c4b71148176cc44017414552556882343030507a3a65d8880245311910800a51918231b6980357e3a0445054c11866ba9225d96 (by decide) (by decide +kernel))
                  (checkedLeaf 33594432 256 0x1b1694ea8a92b071745645326370254418658629a7633b3a770161777261308d3203b1788369784839223442446127404065145065b18365793b1d45145163475022895424ea6a74109b906b0cd236a4d259b6120668d571884673598db334554074515159611267367506707557a3f37049a0257a42026313264564437c3872 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 35691584 256 0xaa09526099257a568bb00172334915486b4a846273666223445a13e21b4466838a1697a6683426535ccd9b72b1b905357553721526596046244316332257566b46897560143053c55617a322731a7b77329185cc35207937e24aa9c5a4cc1003848681d32a46127444c2315a20145541a3d085426d8676a30543446993457387 (by decide) (by decide +kernel))
                  (checkedLeaf 37788736 256 0xb2622721ac98759353854456c45172a52d467315662eb4c1d54a701b343422515750a842448904b9137202b0534524dd89477359293238564502777856a8e917156a33a832a1494173da136512d5435f7435438b36b14b9a3499bc5a387e4177761c778c958988214008649079b9b164811c0637aa99132343cc105543833155 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 39885888 256 0x3505276cd3403109496942624b8c59b6d24653d2334d544147462316a46438b5d52a73d6425582230306dc1c16438854d2db33e7836e552a28114dd98aa8224878c4428a7943661d1145157733643d7400e42431a76502249455ca3970477c5231721b4934904437cd9259ba9702036646d073305069253346a1c57348c07274 (by decide) (by decide +kernel))
                  (checkedLeaf 41983040 256 0x009e81905437663bb3d1c830be8146a752c3105b23346ab931866028713c14441445678a36c52a3257d140e52b38a4c78b527975b7345178926617383c748673b071b579449bc52584c3b324a6462102c79743b2112485b347653d3877345d844a41d7aa85443b733a6256bc6c6650e3c43334b67438240a28a755626a514402 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 44080192 256 0xe99c24358759721a5bb6ab14396a2d400452b39692703001854709033b86e636489760783331547367b14c341862466b77664185165b735543232328a36366612c93a395616a04be293540421a6c5343a06615484c2238a514a35ba9598532594b45458d36d82172943a77b494537855282422731113c65a8271463667e07100 (by decide) (by decide +kernel))
                  (checkedLeaf 46177344 256 0x54365b573a2386b62b542747925205642812a4705553ef4766547673a048462c65a04065177365691a9446249ca64319494634657648635728594906b4748238530c6e34ab5b189588163339106020345864625171e442643c154642255623572058ad26b521a9b71563025b767382a6652542135b8171645a628a3597475947 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 48274496 256 0x57b1dc03329b65555a13a0e8952029c73c030666223196655c277994a59536647c04343365007015ab19625b557d4a4dae272471a7487115453be4286d1457610145800f63373c314a332f533b132745266164658c6a76157294573a17708221915850b16758ab54d6c4ab68661414423178113154d4b272593442aad6c6b335 (by decide) (by decide +kernel))
                  (checkedLeaf 50371648 256 0x2c588d3683520a6d617359635d82757965d98e10789361906331989765002305a673185ca06718b5b366d95585855188952ad5b568926d504878a016354c3823854326b5c22d39319d7127ca65417308a36235d51266474aa8e1750bab446282617554376535449c6296b363c291446673334490667b4a53649145db3448280b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 52468800 256 0x562759646a6e5b5416b93382513d66a255c32b6759436943553551638a1264567dc743a33882050d28d9be118a621163b86713080725492403b167b735b195433c841412ddeb73a53aa6559251004175562a93c306747272c722793cdcb49193387647668556105495af3365a53402c56b4b68276985666353831659132846c1 (by decide) (by decide +kernel))
                  (checkedLeaf 54565952 256 0xb7853333415473bb64553ad7a74757a9a33e4a212727526785476a6073175a3a20649384632228b49345a4ce88446008501a89c7207c2837374455391567db6515d62654314995830555c5076e77835e304c3aa185527b3156603b77a3340542b9babb5222222d134b7a1836b14a07481a4266208504a3422736ce6489634955 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 56663104 256 0x432583636172872c56181332800386b19e1e8e6b55414c762ba3040a6555024369b246b264a19b33cc48053533a99b445937331793764056437e5262555425935a96414751b3b41b576305668e57483a49365a5c6312075237562853834688269d1514a0413653473d724471077686232475573434b44b9200612408837e17a9 (by decide) (by decide +kernel))
                  (checkedLeaf 58760256 256 0x8330435565d3684644415322ea66402385332978248951c3a058117477c2b2a379042a1424459464a6504204824057425e746d641b36c143014f457354db4502004a1555405529325a9b5510445836b2b5a869363194d393484713b723674479c37a76275740a1a26189c35c4bcd61b334630535371655ac63171369a7492643 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 60857408 256 0x80b9d3ba20491132379547677736982850a1354473b5e53233738866437a47b5805543a3557239d56c4723c58b2174b447061394576033014659b4b6156c027c3926225385b572771284b4b730431442245341734730038e221273414e70d066857d4d586c390dc3140212353875209b5b57a7245472a155275135a565954363 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 62954560 256 0xa3493626e65a362694621c3434590a23a9152706859231742e36143a276201502d50c959b257764144870ebb47446101d388e94562528434122300403439a51b83a035415e4128854b105566212935236b43b932570a679526515695759e569845460822636867c5b3375755262a1b908c42a58869c669c3379174ee6a967956 (by decide) (by decide +kernel))
                  (checkedLeaf 65051712 256 0x530f4b3a53806285c250229452756723d460239926a33c46372c5070500a14d4239c26a593734542576628c4782b543ab202492962362a4b62b83446b2483455c46662d58aa398374439b6b55b34a9231bfa6a254c3615063341b634645465762866167a28329ae56144058cb6544b3764bc53298235356194422649a2da7199 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 67148864 256 0x1549148644480a4e78435267232b61284232747181c31355787371146e65564649328242d2544514a321545a4c3244602795bb2521d858726a5a34753a9b3702655827c2b1935749394632450a231101b80335828c12b25c966453d11726844d5281b52392491906646844244d6d58789404572569e85269331093434b8087c5 (by decide) (by decide +kernel))
                  (checkedLeaf 69246016 256 0x2c0832663a54d2687085727245c737427431565167135363950c83423d576703c348237a420602355622d14d34a725455cc07742485123959912dd1a323453a6948145006a4154b419085b61a444361563933304437595ba34124b65e3152caca2ca7649ad38d97387992d2984946223515612058777543566139487b25a9033 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 71343168 256 0x147380436b67d72647e39768248cb74b3a5456332547586b074d2134025020136a18a947849c394d6336da4d939abd49ad8433038351e449522438b57222a86c25360ba485b3a6053412475cb5220a536a6337253322b7a56038360a814155487033c23a938e756868932725671a6bdb6182b58764b544733776472731130344 (by decide) (by decide +kernel))
                  (checkedLeaf 73440320 256 0x327e33284422473c472b35728595291c43251526b37266800a268139338b4b5573576531631841767422b8362022477901053670182417331a32702bb5a2631b3844cb8615237d0ab143a5396c4323b172ad5675643952815473d9d237554234333d43b5b35b1624543d4245ba372287a56628b41c5603597582285a6823b522 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 75537472 256 0x32b9b86352296041d47e79b7846b5532357313d6ce4a22894b34b926946444549843643537425bc36523336a473613537026589a3819d8664437b52111543896514d416413552404da745414b0bc66b74951126664a9303b1671a651b319115553353b129bb6a892a321957c475c6465264d0754e88937577143b26605710734 (by decide) (by decide +kernel))
                  (checkedLeaf 77634624 256 0x94254536862446b22b03376425404070d796119b7b0843c02a6d75d267740336734588a750675794312d28d58731002a30554201508787dcc610067a66417334635d96524427325303b9b62891e3052538a8d622ac11386535446acc63c4058357696a3a3359660a6378c845357c8e45ba756284c0741cd444b47723638d815c (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 79731776 256 0xd6ab98035e25334b4a617825667b57764261b8d5563c2d4b2bad6039a0560b28233b6443a925466965333083797775528b3a672813462866564c79b005876a875478445536a64904a2034433457456554503c22152913a86645764563845b60a9379b538a027383631433972a6841b6d32a62d966ac22628a540496964454146 (by decide) (by decide +kernel))
                  (checkedLeaf 81828928 256 0xeb47a725004a28149112685322417e367a045ab9b036d945132372642b9b51bc2645a29a637153d67872558542ad50904661578768475ad745a1d554114cd298182373ba80428545d4862a9310331841155498c688a44ba5137a373336645959365449406675837018a1769cd52776ba654482140a6721b583a6b2360a519025 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 83926080 256 0x447324165483414252338657341131015bd519434a5543c25538b23c4404c37613322a72d023419437a903504ab431082381d365326a9e8d91724284bb946760e8568231801436361e84b380855402332ea545d0047335413db52195320e9626220e84781c447745629290ac06623468b243518234d867153437eba424183579 (by decide) (by decide +kernel))
                  (checkedLeaf 86023232 256 0x24448234476354a65a1ad3c341347c373036959584780b244206104b2b2402d493449a6827a7047465b426844e28414764768786b26595783156bd485b5c51765ac4da6a234a348002490b031d23c254dd34620bb23d419332693b6aa23346334824932285824768437396b667609b229739721433d3464c4692223e34793928 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 88120384 256 0x58e7603985046203c777967561981885390162b106aa36459186428723640675866544281147633260d12b2c2b979db665996312150822454120633278595262208d4b5824243434657a6d3b94c664553cb7722804485907582d3d516725002591bc56525b437a668658123c01014950ad6006455c377772b487815647942319 (by decide) (by decide +kernel))
                  (checkedLeaf 90217536 256 0x5694c381462552824f8627451c7e858272726355921b795346b4002723741936ad556176534417c055133d32467aa94c3217312ca4dd1b01926235ab1028be681b11b9948a31464273812865b71903889c777b4736e1b8c148c46b516b0b902605b69746768652ab6443e2662035c3553548413671a383b5853625b572052479 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 92314688 256 0x9426902531a9a39a42b1712234874a12a773a9b6614bd10189807337959222545a75ae245a665c5d324b64c164a13076347518457b245cab1a2798743152b655206514562a03832b3454902c503413735b066535976b0746156245918e767322b31cd678743276df4646506452b834bd76bb0444856032d02bb3279536540525 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 94411840 256 0x5023c5b153276ba1b24425246c041e1b46847a3754743272750b0ab96229445510054b744616493a9a9492247652d5a51422548a7491293ea22454a27a3687639e47513770a4645703274989a4c0d77b2650892331b346d2d7a84b282cb9773b1465ebb2a6e490154532521ba91856246eb7040b60680a6332775833b425742b (by decide) (by decide +kernel))
                  (checkedLeaf 96508992 256 0x45734905463643163951319742543271254897a223879086054155204b035116568ed23233780677244e335430532443a96143c0546c6325b814777d40b58848294c2c336026994243ed835712a7943593692ab0539203c6045c626c0b87b505490963726343505d30021155494b4654c1a764462054273437184364143a5415 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 98606144 256 0x8d46704878715b7653b3517021074737499586526537472a16584538be33545543533c51394437953531655444243522546d36e9912e72b15428486c3c483276d9ab45b3366412626456683462385a6d973726663262a8a7b5225738ce513221357b19821e5667248862085a26b123508421b03b6423689245a44561bc482954 (by decide) (by decide +kernel))
                  (checkedLeaf 100703296 256 0xa533523300296346583c20730524457405c181637bc55863225678a26c65a875434625956412845b365b52b7b7449b7a2118b237363651822765dbbe92bb0340468630387678529a14aad86633a405329792d2268576c353527c5995b66086ad866932604389382163a8327043a6534b3a2a28391963208585b25d3e4426d226 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 102800448 256 0xc5516545237110213875542bb736e153515f3b4814161b47e80c881214b7166557bb74b41193c884763b4762764584238395062942426891b907101303b218d1359246c766b63281344681735430b46232914127d243c8313481653e15a874567b7739542326617336476072254417037160c6374925cc405db5754364755717 (by decide) (by decide +kernel))
                  (checkedLeaf 104897600 256 0x6241d559327353334572b131b2385195636f4393665440b59325d4593175a083768223586465327694938791202142f9383434bb264254039967540493b4967526939b77a3b38233b0a8c3352763c11434c764300d6696b19429d569a133a8751794c2755f2325c6366a2cdb23661c54341176ba37786a3c67655b6ca1887083 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 106994752 256 0x259427a6465763c70b107234737854115d13c40797557abad4b555127da25c052822403536040902c68317694369b0727a633a7a58834448a5e4835547288966564b055a6094550b546247436b86412234154504887213b4827a5b6512406c785a3864e7348e22760157a9244850635a375882237382474693b9333334293845 (by decide) (by decide +kernel))
                  (checkedLeaf 109091904 256 0x668333c04a47a14012764732a27856d805ba52cc51495848456394b4601146c511102128427647c73595760d09085264377a1a4017164b4c453248236686a506b73557254b9684440a5db3442864440c350b315a4225400c1a57585146b606038498eb466635861b4d63938913559328b516112371492823540586a8e65d7545 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 111189056 256 0x3da5301bb62276774363e9210311322647332255ab4641341314b1615265384a3012529b54970c57d0d524395630464160b56789616370597a1415041375853459445a17596696c3cd875b4a068743172084609561c8454740ed76901c08b2dd2962b44b8395bb0b7264eb5ab52730c656652d34485b736112116b775653201a (by decide) (by decide +kernel))
                  (checkedLeaf 113286208 256 0x22b7775bd3d638591449a31e6232768449907b36546431433be40dd0c6eee285467693a4b6519494106ddd2b5296154c55583415b33145060a1662444b459ec7b42041456c58c55640315b25035464485a52a8ab833454a1874c84b420326b6ba60639e4b9a75246e14543a4430799034628233353362471226471d3725e742b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 115383360 256 0x2614776c68d533c6e81136543337311c252d66813255a568502098435961e257c488b4596419648a376063033932a37c226928030b220b53c5c5b62a534b3bc55b2db63dd733402792362442b6275a647b815342673741283360d11b98b1d0210d4423b7d678741846562ba83a217533a43451ce256466455174b38417273345 (by decide) (by decide +kernel))
                  (checkedLeaf 117480512 256 0x830269065479101d52652112531979769447b47d9653424f12114a5122a54684337360ad67435130430726c4658823a55531a52416aae7475213247b02b6438b3b77631e6436537a54733133502a362754503b26a9e9042c200b884054a128335482a35e55e4356a86032b8123baa32964388595e57e3374ad45556b32374348 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 119577664 256 0xc437493507ac4565a08312b2993861a2448b889093a82251572a30552ab4b096b8bc3557114990723725355664d233958486b41831933511b25450373b7b01925176340987b44c366161948ba462306b223e4448059b6433645440a56b61f63b80465d823808004c43693d65b16d95b3715a936a2863a5a4765cb6b235d5ba70 (by decide) (by decide +kernel))
                  (checkedLeaf 121674816 256 0x4634b5b2387b35788289261cb725466b1872b651463674b546450652622402106c3a63bc60278ad1ed1d4c4323617306526b659773d982a0057752cd64910c432e57d3b713780367592734e472c958ab1034c7242333352a23a1bb37408363871b648d582a524364590314393648c34b5b505485587c2481ba56526335510b64 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 123771968 256 0x8b51899565a3315864b219176c4a18278b95452d4473bb3b40926529561624675288599782055b8515616754388535762b1435d7096366806367e123231702d716887846b815373ec0711857c4aa695566158058d15845a04277432b9370a533d9b5179741504bd7d026417a2573550172758375d414a5776a5359d2316c77d2 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 125869120 256 0x0223776883795811074c79d93a24ae631b70593924153301b4359125db5896838472546428072775a432183564a091d84892884496334723b5b381a18c8601a77c75620645299452045233303a96a33a35747658c6221d59b5c26852320e06b2407110b660301a1150b031675444375543b52150563226a4377db73b5c640044 (by decide) (by decide +kernel))
                  (checkedLeaf 127966272 256 0x94093457a7440134795b60729d2591774766b1246866640583ab50989234550349502113a3221b13e24a245623455861132570a5b6c857bf403bb82623e51a38386149b3b03d82b0b850031458bca4714817396f885a3663542820276a0c27552c133714b42876c2c3545736b885234242776b0be56b725a5c37a28de7476534 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 130063424 256 0x257b5e32b58496b520c2b2bbd47e3234c805483855443765405cb63331b1569d24727346840965b3a35a3563335423b453b24522756458c6cb28a46426d747763505203763b5235a82b523561457648733473396749922942b953718594a8375238af525465b0087134d4734125445565c41973c546c56221b584b38341b7684 (by decide) (by decide +kernel))
                  (checkedLeaf 132160576 256 0x33e6a9222756552056949227433260b1195c2b7a5c59414c76b13244a32ea768b24718111a6620003468d2602261513382bb4151976da66b850101340da4574521126464652638c1807934b0980d714343894b064358288049041cb8176791543287338257c582b321b3848230513479b380a678266741375925a947342413c5 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 134257728 256 0x22a44445731422313e9453723c84894766321443154a02cd6412665b1263bf71c57565531704520211b3436e33336b5c066669339452505e5488375d37677232624773a41d84b032c8444ce1b7386236a48353a27214873c1942533255bca18b5ba72675457469c4624c21695d168c9328a262e282458278498074b26325bb98 (by decide) (by decide +kernel))
                  (checkedLeaf 136354880 256 0x343a2748979475615155e32b627637368525154d20d59541a0b5533427ca8964d231883655a9d481026d3348cb4a430c2066b2665364556926d658957bc73527310891226b453b359b61a232c48381a87133cd7849712836b03576a95467b5219248544322993752636537302a976112585b585a5569744d7566e2c11d429b71 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 138452032 256 0x60a858b8273a364387d356416191535439b830e08b505434a7b31a551b28a8838447662d9332572234754884b9c72b17d1a64305363b3c2522b447952b923b65351652457619450e37242496749b664223b23d891a3228903ebe9614c666a46d241d6146642437283a4b26040b497b61023851982528762544c2708816762dab (by decide) (by decide +kernel))
                  (checkedLeaf 140549184 256 0x93649441308736b28b744a9940b324023764536923733f6173509a285199468462b0826576ca3b4623664c87a4c571b465c4581a2be00a0c914c57e7259ad9333740e545853422650469b4bb2635739b6246b0669168156c4d3503259600b7d259645b2a86808357516693475303a3338527b5b825366b22bd123d2e6b902026 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 142646336 256 0x27373cb15d1b95178b2c2417431472a5082164166420942b4b43296b0302549c717056d0039478744b1a2b050757445a4506418ce726674315bb036628102d92e4353412174772c3839635a6020c8a8694b6d4530585358450489b29a3a74b73de117261b56c394c53cd20b22342b34695a23729582349585145431c62b84386 (by decide) (by decide +kernel))
                  (checkedLeaf 144743488 256 0x376451182543582b86274656c25c6922123365111ad80325c560b735c356d267625224113416d25ca48b5545f9bd78cb86035621b13425584603b6b15220337506441173144465460c10424a33e53a497616437423587a456b172c402e4558550c9572353b36b2474a575430a25293666054c43347c179334804533744995783 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 146840640 256 0x68619a4b83523a905544583e034a27a5506e923552662440924b460233a23557626517483a5073882393b82a538ba3427434ca09445154c4a405a3316562154168216bb9908d63c3860a4b102c65d64c2d2431b2c6419635a7b810d5347a5411146c69385808a6b17b254624b9f63d86144b7571236655341635368125b16395 (by decide) (by decide +kernel))
                  (checkedLeaf 148937792 256 0x63494114367766628735b846250815503ac7526b14729e4a879748353a51de440a57761158244393509768a2621169355851e682e32150256846811462589a813e04a30ccc74444460365b5f12053911c8246b8334b534976b179046c859b9d5a55640373e3dc789a5b75281644607da0423457c222584448c519e34b0913b54 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 151034944 256 0x30123489922248a2651788c2584d06b630811055a9bb7e40209174409403706266b6217a7b62195550c14253945455893883680c4484451560a9432443b3356a331523677313f279259591648115301d733ea33879114646b173087b434623c5433153332773179268067409c916266a07206d437549414b25331283a9d245d5 (by decide) (by decide +kernel))
                  (checkedLeaf 153132096 256 0x391a524224a7b47a3673847d9366358556b9711a559422071cc5c386732b237cdb3a761763365196535273d546a586390485340823634612364914729084c754740c65d16792586f3301022b1c816584439a0c501c753941095413b36488375a2608c7b3704764622373b749526124167237314614873535554071527a8ab722 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 155229248 256 0x5117730771084974440783844a176b45634446b2333373b277353a26412556c6059303322b495670bb29b374254354145703446132837548577449046566548086302208e98b56a67137423902266b664697b3777b6464633e38446776a777e4374665b3856746b45585b325c777745673bbe587998a25671456b868ba740e33 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 157326400 256 0xb65315a522a726db3562526a3418cb70333763942430448641429c3354e4543111e332258428dd05449c881ad43115386819324d17594850207463b4d537035398173bb271714ca9783c63132ab6952bd57732a5384d9a632649747755a5736a234631724c46b55374186254542c663948ca448994d147054330293445336349 (by decide) (by decide +kernel))
                  (checkedLeaf 159423552 256 0x2663238cd116593629c731a8db9527575347927a34642024d3ad011463a87784c972b553c9335560a236a8640c3036a6311b31558636834332b5474436648471b076516675b28146223435305b784684a4591324a4448142326b231907397c334d819737055b2813794357a2364bd16214ab3b3694283154657b457652469477 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 161520704 256 0x1f886ca2a519536995458b43537b036c87233905396560b663523c25736b676a865203736ac87ac3d9118ca2942b7a771095009a3b537a663a3676552563b1283579834848771b0456932acc4d77b321a7235b8674663c60445a05731404328175b4515b83523289b9b5295051854925758874c03455a2a69a35794224585167 (by decide) (by decide +kernel))
                  (checkedLeaf 163617856 256 0x776688922747c461a83a60e23a57256b925775514e3328523217b0d528b805aa84c957a744752840a036275c4763349d10d5451025334578781b02908262324226636501a15ab357b7450663a9413685a812118280712b7566b4580543554674c245b47155b3445634477633bb335758171104350e026614c982a63936966c82 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 165715008 256 0x126b62d7802066360820543042b48eb3c755613208685406884557653b6835014465071203b9864426029b68662b4708bc6a303c3b13560b398a71176b770060273576240062a5898137541a4d5199b51246b527185a0b1ab124636340889c525270685baa2d1947277d1256c6575056665eb201e246b63244464123610a9979 (by decide) (by decide +kernel))
                  (checkedLeaf 167812160 256 0xdb4b9e62315758664155894b83b54536637d7753614a6741c3cb8682783ba37b54c869c2b3927257a84276397817b734144e04a64013319404ac73462346192257a4b752341332ab301049135644734583307a6aeb15a148b06951a2c1136d761566d436a0d7136638057b662647d03bb4623446d4042654997a29b00a9529ab (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 169909312 256 0x3365924141914a2b87655450405492b751295819233b1c479193a58578111628932452215865473a627b13c999bb85c94b471334a587583384748171328b6367855442ab3a52334085a4bc58944de578695507b67321979a9539357830a54233011439009279242275206b03b64714404623ab5764153227b25a41546604642d (by decide) (by decide +kernel))
                  (checkedLeaf 172006464 256 0x6b0a45842267526167853a60936022708723346363627d2cba0605225b3429c444537239729c684895a466162c0b314800a44358208026163654dd404d6a2558ac8c4825175585326574c677b7e634c221b3417b47088005194236d34b0c4b5481685422872339c2391933c5343053b073529a320272559e5a39585217b7e15a (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 174103616 256 0x2a7770726b909618c82723a66b4e644b318c3315a760c3a20568655b5387b0a370257328461521207103bb189b1411d8643747c88174619016635462466db58952355486365144733208032816298b0235708a581383eac22b6d894ae5c060182b3b1ce46a152565541b47594853226445470a6445b55988128908764612e505 (by decide) (by decide +kernel))
                  (checkedLeaf 176200768 256 0x47350c528854b409416d23158a4ab37907648228bc8b675d519351b2d428414627736563226269a56577d70d74396395603b381a81c297506559413a616567352456406101349740865458a262522704b3656925d2079c76c77373344492c3883475685827123b447165327953932688558349b454b80081614b5458827a8733 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 178297920 256 0x49f8658254c405973b735575b3187a36468092824b6454a33657039720959533919dd69778a857a1522b62ba6703986659a4c273388897d596033376b39467855b7138a4337653802643b0865b14621b447c357449a38b665c391b676d6643d748457326db5d09572b77968289834274a3138102c57964b13338037399a515a5 (by decide) (by decide +kernel))
                  (checkedLeaf 180395072 256 0x2bb821b71740a3435344351b32a2d8058f738292290a36e225b52c66294c85b530764521b04a10587522384472544b255866a9a1261a46131451a041136244a3a4428d79863525064d223d143fd88339b24037b564bf420bb5974531a764442663361d95524532a34a08318348d255201346275763b2d5414330b68605259657 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 182492224 256 0x4525dc58438830a5b5c2642a190225604567b77b7b16b7c892303c880561c1639cf39b3446657a30b62226779202a3aab5a911d42620435d84b14271269723936445c13284585585490553a7851cbb88038b7634426b0b95695486044362626368263b565b3b04b16ca3503353956463182915414e04534a86577034b84b7357 (by decide) (by decide +kernel))
                  (checkedLeaf 184589376 256 0x73766c65845485672584cb6c5c70d14be15836be8c634e6421a262641267a0549864626663144d3b66b4864489a733a446a223368658dd6423a31b177c1dad86ba24c3415c81512a4c82483943a765b2265225822328763674243838980552242b4692052504d8a82260349500539680d10739391b8164556251365a783d9b3b (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 186686528 256 0x42482033770d202a35290d051666234414a34737bbc058064045c8025306387a5735b2628867052758773934927f8a16213b38334935537a4e22cd684171825461544614754432a58a1472302556247055e7258696850db472645267554c2a60258b2b123873134188693c02637a85c419534812c7475641787a38287b13547c (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 188783680 256 0x62c365151456387a5704686caf8e2a6b57413566321c5857338047272752621da654a6694567a0a2a7651cb276184566b07332483241318b7634a528a5c7283446d276463533078558b0e655383db43621c37143b3395334a5041538704e79078472191560768784373b18740658945358496974b634344b6867973380935157 (by decide) (by decide +kernel))
                  (checkedLeaf 190880832 256 0x67dd15d6a7a865621d2c591b2142b00044671b7972da2646a20418d49314836675b6412b6b7155664b4232740756874608814b1b36c08b9c5c84142342e447f84936765768d636413c228a13ba6b6742536034de505927e201c61484347355912b733702622b77c7d749a0546359d48b58914b4b2b71a9e8a0fc36584806595c (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 192977984 256 0x2255993758275380340295b0c25619b89383b40121337542b5b4d349633a4342335561718963b4b73429a717039564c77ab999364478253d677368b677474b0b13457e4c887891610422837662418515474361162422776964b436345ba30763d3b312c8231b1001213496325859955182c934a946bd81b6b6995b3727660684 (by decide) (by decide +kernel))
                  (checkedLeaf 195075136 256 0x27360a10a53547d540b652557667814c17515736a013e406945a54783175671b7c2462453795ba10d6348223111c4b36494874cf487ce8215425153735795992572a9843771214636226835358ac5446b54873525654621b8c077a37805a48524355b37784b413d5cc66641120874a7007454c2989b4254cbb6b057c767e1073 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 197172288 256 0x6165349775d6033426377b365695944c163123658d6b9624630123679044b7566a940406a1100579bc722278643171d073626832e7d672326db792966d3e3292464bb003203195062369367d5072b08c9393b02b720c16755a5910cd96378b052060ba70353437942d8ab32476c3a8573630012d44667334840a64774a621452 (by decide) (by decide +kernel))
                  (checkedLeaf 199269440 256 0xaa95b2c6aa163624842c016340b3d5e3a135491534b5158714954d4032604212446b4843cd73744b2844917239eb844577051614d441443f0293055033eb1b561191748448b29e1dac362157624143632064453383161621343a54335a34283685340745291541a5914284726194c40450373634724373909363439348342533 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 201366592 256 0x268452597435690ba135b98b56b27fb91256433955c1478d53ba745b63b99b2252452a84933181b6506014713d8a157458874262652ba365164d2234a922166cc457122542946b3507355772247678522204c164d0336e545b859345a66b9799434b72a4a28345c7267012c7160c21237269a9925dac462533354226544173b3 (by decide) (by decide +kernel))
                  (checkedLeaf 203463744 256 0x435e0538a43726ca2d1414155856b8701c2964638c5722a9b251b332831793d918c525d1331c854529b4b55697b11133343725854ba86432473798074d7667d3604593a2805666b8b473943b0db83a971504a832d435410705790d42257a3730c7c6b553272529856d848b337384747b78399d024332b17748b4644614312813 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 205560896 256 0x3ca136b62abb865694831c15913a41b02297434c9355215930bb46a497235284d63a3b54063319d3433c553d681029c558b58ca37a30b14d25045326425006242522232651c6a418024094346b733c4265574954c2028464654a618506b4c133bc3a29901b4c4b4336a755134c416555361153bb253c66135c738675d9638409 (by decide) (by decide +kernel))
                  (checkedLeaf 207658048 256 0x4112922a72a1c740701556790e9734143246978a3d48636868782841ca18b622a4091153761c74c095386b22bc7a73d505821a89475435c8a74403a6584750059825c434e42263370d71a413b551e9264692591776223bd60d61334796543320243586242e09a1be68482c6c46077973a55581ee538239436866ae7111417058 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 209755200 256 0x529500436586227502e765c55ad34388442352d509684a4e414b3484623344655434973582276160564cf9955413552736c5493b739b176858255465183a57d69d21453082a364d06b1611bab155664438e24a455154813b94892449944214828a4793c04647761232551b35934345233051c15244834b4550759a8355477266 (by decide) (by decide +kernel))
                  (checkedLeaf 211852352 256 0xd2e51227512247b1450324354274e4735608cb664a01b522107862b48643764bc1518704644a615d01483a632335077451a3456635334346c660863546588360714aa33b42664aab32b34d76133d27812143212765255243b270825446439b2528f6379778ac957a683a55c94eb48953cd2d66472462538a2533b46088644585 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 213949504 256 0x356356459a45cd78630194702d5a68019b25462623cbb546493bbd6e348b26164275578643620589639c637736400ba586832231b3cb6759229cb53d237e0213444755825a430cb23d897a4669665553aec672557533a6037765b8849049873634c5382c3c0b343c03b3257453ea94880b12bb361584582a9307233236438116 (by decide) (by decide +kernel))
                  (checkedLeaf 216046656 256 0x2403552914204e8586487675941c1309741023739932913728b44cb962060504a86bab271136244c74411267dad84652458b52b161a535c2551b823605584630989505846687202434a6d7472879793b9bda4a55de13c667952195760728531675446c75fa560c843b0ecc10e413607d9a5551d14a4d72d7b616994857d5602d (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 218143808 256 0x343b57e0747088a4a7e79b47c74c74302848264367cade6b18865e11309827b939340048833569653e6b775343764b0c4396605747d0d1443f5478553c70422679344993406528426b14c5b1cbb5482b55b94c78734b155385124823008166b454b2e6338475336b449c524266880cb7b5571024417207070565e2263d964625 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 220240960 256 0x3d216046d5d2354043760059c554372818b30474974423866ed44558e262571425145863622d16153343672679426e66a54a3bc15f39c88c3368c49cb70463b05b20b36a4d61d466251315923718091610461d52645251261655398762948e52320baa12557281315246757654435a71717278786355835a0640459606340668 (by decide) (by decide +kernel))
                  (checkedLeaf 222338112 256 0x8029020b17664a4b85454a14f79130578501683ab0c3a751b165a3151a4695367e2e733c0774e11264dcc13431a317239712c1d45d4c35652526332692082563eb7471ae26548c5565883f8123b3a5c5a4b2416a6152844239153d14b688bbba17653417507392251760ab8d5163417d677d352a832428c7d0c8094178954504 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 224435264 256 0x1537752661a20b3105a66224134366b633cb0235bbb125786567523373531b14b879d256c6402e523d42132385b7407748b13c99ae8621c457309a32246539b0b18e357884503a9544090c477123c61a378406330993a6a43645573376de643c5782231557642848858175559409831161656e3221540782388e14527da0d1b1 (by decide) (by decide +kernel))
                  (checkedLeaf 226532416 256 0x9444d7342955aa27a3a14ba401a8542bb572503510319408303b5a35771b21c964337847a53383944066774344582489546ca34015448952584b307215a9226573721663109ed32179407a139301539450a0b1346b0740a7420247dd46bc6683632149547594553ce4233476b21813296445385301d5178419a363bc95b76683 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 228629568 256 0x2204393656265377b2654442558142063521701b03334008352344425483141451c743c8b27fc66396956578b51349b77258728ab4a5a065476435980794753361883d13363a1554839135681448336194e948a7c60baa539400127a5415944081284057665756246de9e93872986a6870169b227a8113f353b87579c8844522 (by decide) (by decide +kernel))
                  (checkedLeaf 230726720 256 0x71360957d2441a58c1262b645642194396798d805683a42a50936d18c2b02c5173a65424c9833bb32d3791756b58484848303a73130c0114339823424873340259107427da723c3076c24231836236429b2975307b365259d384581c23158a355a861055b713296558b38b4b0e4c49360d433221357948268747278337399d88 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 232823872 256 0xc59b507d1a0575564ec640334862e8b04b582452e76537a954058362635852615b53522232015a3a1a65328508cb63c3845383291bd4a1c4426382317545226355b013308951305952660614352583795680251b143055ac76767854283359ba3836358a74b82355a55490d8233396513b78c103622575330525894b3de560e6 (by decide) (by decide +kernel))
                  (checkedLeaf 234921024 256 0x4723de63c36262518ac432792353417d32c85a2603e445457115375d98925044878746504a472341375355a646618b5489c431b8357ba87793a3252e51824c93d7d4776c1739c55204094256267c12763a44684417bd23894766777c1444835143507683a377649c939563183302b5246b5ca4a40c28b5602773482314047314 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 237018176 256 0x2886578ede14a23043516172386465563060258089c44194f8472574659521346ba49844733e57b4437370b955245a510b25a0788bb965566a914373c1b29c5cc71445e0b21465a3072702415270943772ba925608b04e30b34461444b8562b49693134985331168753374088615cebb85a219644a0863924d4ba1a4236b1940 (by decide) (by decide +kernel))
                  (checkedLeaf 239115328 256 0x13664176c43307756458d9a86504204223477b38973a453358674472271439b26b394675d03266548378205427d8b5543e4594376655bd76a24884445453446a2376b94461b68933b053408742b4661807b283393687a4d89567843a5a213777362823b1434b372390692673a243104500536d941319c63d72787654245635b6 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 241212480 256 0x49e452094104c13a40ce78268a47669404c895547607866d4b32526d3a60a35ad332a7569c577169d446114841768d345751636241551d3a957370f5c674a71533475248b0b94445a72a1134632174b15c03817a1307b951c14642243358ba0a3505a66a945845b937155497e69732a8b76c41560c720551e531e53c6553157b (by decide) (by decide +kernel))
                  (checkedLeaf 243309632 256 0x461ad13c367db01296746a4434c86984308726356c27666b45594666db553535c42639bb65466a267204462e631b69c471b268c438b5d985a37152063474c6552326d59c47c8c006c846a354043a658a1427e616ba17bb450265366563622b46ba894455e6d867e5b2dcb6c0b42a2709d5c83132580b212b4110477951596256 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 245406784 256 0x240004b467cc03a82523c2427646aa6b1604a5a692122152350330688ba8294986464a3c3c51c8b2b3166a261622a005889446428e5cc2d74ac2a752a1e615623c8958703639618583879a6b771570a57ac803324330331bd34547654d4a927213463a5763006ab162942567660956306385064676aa45345e3360465aa45897 (by decide) (by decide +kernel))
                  (checkedLeaf 247503936 256 0x36323b4477434a5b815933623b73a05473330475a351b4765457a5663450d3d740276667415b67324756594756da63262c7979449302844431c05830654874a2b46a69b25540025435646a4450b754022956a4a312d145942ba65d3991aa372674554518b4b665486295c56ca951877c80a2065e054622276e63209168351705 (by decide) (by decide +kernel)))))))))
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 249601088 256 0x5b0b58b8d33735136464672267b637a971e5776577bb457bb9563342b397754022611653137c30b634701e6360224904d82a4a403465b45b8955334c6a1660c458393672583255a7126921751ab664377265a79b2748657f034d59708b026589a60adce5435a732064308372434a118669629344aa36876c97b72a052178272a (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 251698240 256 0x57429471324757b4b7240a3163072842340e16bc1d07b1390b6856462573308854401e19c2013051c3b73668a3982a5401bbb564584456591b32222d9563541995cb496b1203100664762b354b9c723a417c3666a69d378680379a23822e03722551839614523618444ce5c733a01551d6561990121250021a915458204375b1 (by decide) (by decide +kernel))
                  (checkedLeaf 253795392 256 0x2e49a7425b3736e7b5570898528b810a302c635114c171958c0308ca2530416099116343065220822bca42074b37425544449554b033b5be47242c7873440416283454667b6eb4554bc469232452b6319281c86573620c652b54372457454c41c83368e632528d65415cd90248685832837a46435b583a6a12305352658528a8 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 255892544 256 0x626aa386b4985713348c43577836c4c448c487c5c421b7658741b54d4553bb59d544f7994534813601d7363593b7804aed55b0a08782eb874eb6635c9976435a063878807c2373534ab5b44632a663686a68609d628536539209522301325d57b69b38d3516895b9701489044b7250162137b36739850ca739949152763b0b46 (by decide) (by decide +kernel))
                  (checkedLeaf 257989696 256 0x5244c502c50414393594a72a34311754b69628162344571406777d8845a347d6db449444778c5765021664e613535b95575531220763594322b645244735716b2415c63974171619522ba369b43363635a4383a6c3753806485325da44361131db84d067038235286444230734146a6b42d5a91610ca4c4402b4440e592b7562 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 260086848 256 0xba4a65c8203bc364650537a30682d8325084b3786315917347761b4224c92a73512632641020267427529492527668350465b217a704e6464327d56504295002139803405529172a471a7b17563553725b8086c15975076b2358d83562857b62122327ae2544397176a3859641253837387976e02032d750148c34061a39a390 (by decide) (by decide +kernel))
                  (checkedLeaf 262184000 256 0x40356b974a83625670562a55649a1d54301586db557309368325352638367a4b81b20b8036107e3225a2854a13b51a3880642756534205a60b48554107b532674c2b10770a8739955061b65c84267748716440353663439247aa67b575a855670865c1321d4b3bb434954593b9d89d83146d6a296280250dc7341374462d15e2 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 264281152 256 0x63366362768125297502b4c86e375a523547477315027d856a028ac9586db764413065ec54a213586978b702763393632b214a6c839942b74ca5b4075a21d254504442aa47256b4921375782482350c458067b2865464041cd64b27356c40724bb9d004a6dc85605443503844b0ad70b2617e74466962618620663c3430371a9 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 266378304 256 0x3622a240b3663b67a04325144416140243757325c35744c54444a78630560b5916bcc632644d63402345b63c4895526401a51906c464cc2738055d2646b92b7753d4b9505055c76b96b30596c747079533c1a63e3a72734b4b8690ad36175b8d251579ba226132962475215a4515522622a211446b31728b473c74842e025a89 (by decide) (by decide +kernel))
                  (checkedLeaf 268475456 256 0x58220ce5810224336196415b74049379427aa8813884137398604489997e9816b262625c1b4b4224803d264625a329b80c62445ca6340843d4a9565b465975623c6a18c25371378221133b2518915a14673518014f1752d64884d6827c4724d5b35b1509638a7d872b074432b4737a08b37822204b445d35da7253201253b882 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 270572608 256 0x58440474067656536b378245173146528633b616a235114345654b14b153165266c75c6d9554296338c9563354533732e846d15117582987a59373152b316062b4224537225460094c0248866b23425946a27462769a243111b133313d29162563b86615961510b41878035699003583426a444423b94d7e5b261273737c7317 (by decide) (by decide +kernel))
                  (checkedLeaf 272669760 256 0x5a45cd934145358651bb91964177c267401558063b6263382c431655e626b36eb9098292d7cb2b951c1872bd98354494d61232403d664845c5657922db80a441544135388bc5a12364a76001313215bb4b523498537c64e76231448329441f932203406b2750e242534dd53a6a6673546a561c099064bb16356735385b144277 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 274766912 256 0xe912457012b56545585426b6252b2c1b6872133313412c21389148553c58014030584208e2020247cd429b985063823686813949164069aad4031b18894117752990885b3628756b510610555b6087801264558c43406ab7949141271476234732814287a32d4953197b735565356d55635bc735143b1203a788b5241374357a (by decide) (by decide +kernel))
                  (checkedLeaf 276864064 256 0x623073e5244339334a53652325543010041a6d22309595c67339b2410d224a134830353b425224f54934043543b5805720a3663b217a6735152203c30846558876a35b60834179c57a75242006991e1b6055144782ba776e7694205282857293971c0983527554c134bad365763591664b9c1a168122b4475445a64577361253 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 278961216 256 0x35b523353d2014435893636579959e2f1623b27d59505788507c2442353c5b91174366845506abbe55933b6bc6757455235733d612334b913065676966d2083672761872333d327651c13789c6b645b6d54acd191b52239943200a4a8269986b763565955b755472e34b637747c5155577b02457996274382cd365b0b8bb063b (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 281058368 256 0xc12e831c123544c28786b4623b3195b43154435e694d3934612525c761b4526d3b25aa49c411b545892824538ea719b7308762ab7535547ca935a465679fd4074b62549934614a13314b151652487844853174c720604024134737cb5bda680487212757234b4a771401d46926f3377647472339287724455823395439691207 (by decide) (by decide +kernel))
                  (checkedLeaf 283155520 256 0x61002b58b5c3925992b33846733c26062550841796a063734b26770431445661b8aa39d4629433c666007413081ce833a44633624396335392440b360a040323b4cd449618d2a763692b94a484e51307c4b87d7073346352cc2691297252665345c323967654617eced02657980603f24561362616026d843358a72593632838 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 285252672 256 0x540b7e745d67567e24622278bb041247d07755a88242414a8c72018a264143ba7c24a281506823462d66502a2b7336c2b7304736928a868b38680d376b7587d5202d05600699227327ca6182d33676c43c65b05a6533d14738833363383843a665c25b4581d06985683dd85c94a3e1c6467615783257d27b046c371313384b33 (by decide) (by decide +kernel))
                  (checkedLeaf 287349824 256 0x854367e572a59327873415738267154439a3a478310578c0312139233343a859675eab4535273045944046cdcd073105452259536b4346db13344a068e95421b841744447470324519b314e2853a5e460427438a5824320464d34461138464a828823157432434533b457b55332d754903879483a33602895db2b24c029a13e5 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 289446976 256 0x8bd21a5353611344a5c26323a224316b42941c79584016557370602335ca77427674642524c87060d3b9440342045857222247467a54880572831a7b7d4b25464180b5964354c8232a5367824d67577664242035a35880b2329d2643b6a01ba78b3c3a83946cb34509467bf76b4324353b640483467a77590b8662b8599565a4 (by decide) (by decide +kernel))
                  (checkedLeaf 291544128 256 0x394397c7245232680397326b194843551556b5a77a33049898401147d7b714c3596b5c09b65207d960c45408c14a4cb80240c22775232428bd587a627a142d4213c50a78775191b24575b38baf5324a434252911b44700a47a21264246466124357b5300e7c3796c6a368375a16b403a24a4d1b467642830635665c28d368505 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 293641280 256 0x6a84880a143563d960745a535734783d9545a24852d5964a29426e452107135626648760b2541112243554283b3a85752a44e96554068320839460017a360266556e3310044535442a62b05a5585b8040286a5a05742188434e35493bc1387181171d666671393348590452936453719349085b112806561895663534a8a1995 (by decide) (by decide +kernel))
                  (checkedLeaf 295738432 256 0x1421554ba8419666765e6888395801701878928c4515a544bd0375553475431436130252a8bc6b541892a323194e4849346513548b42763a46229b56b4718339361036420c3674d08704a08473212d567540a68930231429b70a193183a264c5207423782e9425a0a4233344545a64357a7a846bc2a6d95064444043033b7d47 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 297835584 256 0x626250277b75042a4c396051245a42c495543b48837463657728659502cb4673c54494b95627342428655034245263b210935a4a34b98779316258c416343309b8043632648638c13014a67553674334699d5c25e46b875b142b794a4103e069a344484954256d3bb871b823585531482a324315660533913860317990b2266b (by decide) (by decide +kernel))
                  (checkedLeaf 299932736 256 0x66113244330d591d486374347310567b043a7b753c6bb323364345162173b50352868c4a84c42c56b256142887634aaa53458425552a7538b1553c5b25b2b27655b2a686a36b4231a4223059252311b1487120812884d1471bb4903192025677a11051d3dc2230eb849b3b94e5024881726434e8cca387606445204ad023e493 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 302029888 256 0x5e29a724648636b273ab323ad69aa886318c59286254b433601865753a65a247484872d37680129417523bc7553996b21ba4717566745a5495262a0285837e324bc2b837170cc27d350cd65d9607b4256a29824d42ec783a7c4b810b1900753276272736b155565353ba07a976969275a76117555b54335b985d04a465dc7497 (by decide) (by decide +kernel))
                  (checkedLeaf 304127040 256 0xa770db756176b6b5541cc6545987501a729407e508a4322796a9075115b9460a51446e5ca98773135256641302455551594918178625122751948763265216780042554731385756c22ad8246915a9e271604bc861c2ab636456222263043da59b96cd505573704524442823425d1206679128864ab59934449680436057b436 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 306224192 256 0x6558706886b49b854779283981d4489a3023540786d3b66466442a356b4049373e4971d5425a73daa4e85c920977a3a2552d725179147853663958880634492220545827415532415450464c94dc8674414a466b36543151b23453643877265a346966335730343878570b328532be7c734324460040255b2d856765b33eb777 (by decide) (by decide +kernel))
                  (checkedLeaf 308321344 256 0x544374773254c46c660344105622b5907246846211c25633b63a363b3664586233355c78732e2a0733e315667856433331889455073507308677628277299766271254260041a25465a42957a22b754565432e565b0932346bb2361e0b71a9537d75483e3d1746315c65684b1859345444a6696b503a96156068403d59697613 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 310418496 256 0x2150bc2756509d3460a1e685381149b7333d1589293645339832ce5bb6764565433612415a69677265232283195a2a1ba7208a37c2550d9b50b703305a5b2482301b9db59b748b6b03939abd30600343442c542692053053a0075b2431175413ad6334840849d4644b151cc7b58dd425a4294766751a3725227bbebb64124208 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 312515648 256 0x834b239b5d66521a801344704494934a91e724651b0574303873335526201965456662d2904354b130ab2478204a44402751a85373b142b527204803415624170d4567472447837309636fbc1238572b457b7241468b4a6401ae41ade552924c5665bb33b2985cc3787b3748553632b035a52886033463615a00592b541a7c24 (by decide) (by decide +kernel))
                  (checkedLeaf 314612800 256 0x2828c5d65772564b769bc7743073b14678164733215843bb95174263360c56ad50b2389b45cb68722a8652c37bc4596be922213e721741b831860475325574297a372915a5b7d4074759b26485463ac5c8d9682b90565a34b308c0b455505c7420756b753563b3c455ac5167b87d6a62809c839fb14712e98437430554350878 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 316709952 256 0x1773754bcd26a594798208bb5c73c979b6d7727351c630762b149c45992474647b6567b57944af2546131123b93f4b67725372650b203527b355368545587787160534b7845ba41765358688347113aa55b583237321150b6805b36c40407513bc253540e1225a38b32752386441c254a65276052558680c3645835533506035 (by decide) (by decide +kernel))
                  (checkedLeaf 318807104 256 0x8943227540472545a21527e8326557928c9229285b2be33432461f804c046d4308d4c39131649284443b0449b1786746e637dc6a28629472587359254746460b5943a7282323b3051a394c260e315864461431760505b159c73d6594141707687c03de354478ac9997322b46280b8466c276660302154260992056b275c54755 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 320904256 256 0x551c1a144163cb20369e7757940522335044444e5911804103c289b37ace654463184b345595776007a10c164b95873815cb2354117604c3581c984482188692a620462c58d3333621133446b53c67303a25821272686107db54b040402b5973233b926e0a6186656293a004c44684d743458322787201ba1acd2798676741a5 (by decide) (by decide +kernel))
                  (checkedLeaf 323001408 256 0x5643b152665203a67b82673106b42144484b1352b03222c757639935b31353182732db406547b3574669b52d254133765eb65467b3165257913b3614626052eec925b402b553706422b3155a45339b2586533232366433432b075b213c4ad302854613760b2b532c314a661ba4f416105526437762529c4d4676924139595147 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 325098560 256 0x31256645b781146b750baa6452524383394e7ed43d36139529430954676da9633785b784923c38b883db40633615b3b40a12265430d458322724113a7643a7b9792645378333263232a79e9345212be508aa4294717dd1c6a44835872a85024b22700777420585e33578c4a5556664254b534454baa93c914736d782c21484b5 (by decide) (by decide +kernel))
                  (checkedLeaf 327195712 256 0x862556486a14a728b6b707b147434cc524569b396035397b15355a456323c7b964266634cb4d638665562534616352743597ce93734337b36157032f4281281323165643bb61367c5b07582ea344215755bb552a6aa2a412199734643cc5b285a713292417543348ccb638b22017006bb3b9771331242435b56b137797683827 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 329292864 256 0xb358456c69905385da4804c4625343a823226125b9314281467a5245191750beab4225678007a4410986c03878456843745e3416784b7235a76391d0a5b82694dc33626393745304297b845c308aa91249a573405467a262a27425812435131513a3a645464b45b2355767485257e035c443031233896439c902bb4b1926ceb8 (by decide) (by decide +kernel))
                  (checkedLeaf 331390016 256 0x5a6311718584554417495a9497b5335426d3ac348152b68245a028c4353451234d05d6986693254041c451b11a1f26458143a5b844286059354317d3411d04505324469b867e3478de7259a65540413478ba584b948456a601223658a0454479215277b43151a03222681332745409218455587b1b53ba868566148a03435173 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 333487168 256 0x8637ace8b1b511b891a03b8a732b8176219ab38628621448502575b2108a55560b07405ab043663b548b61365487b388213a24312911c15224486457866653b47c78b7b976543207840b553b855055b7523833253c74477735a871b71854b80b3db390317b660232483156a973b6453412709b595d843395be350a917e2246b8 (by decide) (by decide +kernel))
                  (checkedLeaf 335584320 256 0x74723c52524c27843c395156300841d343573163b95504c667b7335e2543552bc27d179b36b8322c2460416097040003a70cb8ca953646603e677b4b7451ac44383b3887adbb136746c428ad851d76096456d55cb962b298167504186c78655044721977a4720596246db285953a3248493c190361204259d13533726aa44242 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 337681472 256 0x57b3b1320b293703541804401dbe376c44342394b0c193524751d3a576b45378546475c7914241d5931444b0536238b244386d4553477d7625b7b6263ca0b4d5cc62d583f470753464d3446466a52540b299c9a2a86d32a2b7434257027965716859e4ca125611cc0a5475a15856ba73386714a823261b6423d32b4499757148 (by decide) (by decide +kernel))
                  (checkedLeaf 339778624 256 0x2316aa74e15388460b88467341353624351578ac288ba95671102651954874793a3764675346430b5c48be5a145827746799438c56b56c7631155b8d47053253b2479c4534247137c3868172272c51b227225a2a029892cb7b3459c5362b06084709025360e1b8254a135069448060154b2b0046531083b61714727984495244 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 341875776 256 0x05591142687b4bb37416b3614625448a776b635b28341473147330340987a6b926101356054831a650fb5482072a2ba6a590c682a9760514324751517768f293b79686b26c4b3244711a404c31a050101754916b876be636b34b426881184167b23b2348837522872d5326970b2464c626bc6268367952271724a4ab75442947 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 343972928 256 0x6a02445a18345356841425a13c6690a97950344125c2b56c7484278182653542656a35261613261890c833f64b6212040a27a40047e475832d43a2413643c52494b9732b9b9d606012587547d38451288405623292403bb552c37d056053373126a390585358b676b2719235442742666723833749b23d70e822152477705b16 (by decide) (by decide +kernel))
                  (checkedLeaf 346070080 256 0x268244890064d32c9092a256c514720386576275594155476c73c485263c3268463161d455b124a4d3a5756209719500473321266407b337319d22927b7a49722c51a555127b18abb71581594094346636c094288ba551d121a294e8183556109e5442773bc98dc63868c4425eab0c8a4da6415e564ca4361347263e78d386c6 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 348167232 256 0x928225730a644aa6360429105d3b67765b5a05cc392269648bd499c8127b1580665572732a55d528587958398895da25b5751c96806862085477d006570436219584669d3825277b65200515c950c423bb6b3370233953486696654351c80636b4cc91557176746238cc54299811b2024394635a30648a5887871628bb812130 (by decide) (by decide +kernel))
                  (checkedLeaf 350264384 256 0x05d1438a43402c92953365b3c64724062c38635634c6058823667442db11159ecc5863333a9686636a852724525c408271c97c9b795438357357b029b2775322022116557b7442314245728955b626aac53634865cb6332408832356605a2ea77d6122b6755b6831451657577568584b4d23733495943a33c6175501424d7e25 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 352361536 256 0x86bd37b77be216491464b33a6615279105431b00a3c912c2853c6238834677b2636656bb237b503e4a458e2c92629b379434665d63765720485b598a434a07b3b41231ce421606937dc3b3bb72c6a13b9554b872ac15039b48c62662cb3676610656438815a516613267472613641b8b544829415513415ab12536aa2c108251 (by decide) (by decide +kernel))
                  (checkedLeaf 354458688 256 0x668460645c1333310b945a5208a3875b262850757aa8220c08124324460584013b9d43947783452165d71122548745c885478462d485d0a7c40473b98655439b7504c3744240575664b407282a55ba656765433675e586b60637c328626a53862b5b5a30466272394b4763e195350ca014c835a9a4b7bc968d19499b92d63372 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 356555840 256 0x5f479436a738231443426a27bb5334c13107125b827d42c57264e0333554b47930527516384c34432a6246595156035114351053b68b465501b19797041b03135280348c7404220556604309163633a436f6585ab6e6c4604672420bca389423a578231e4b4d339320414b7492635182655457232536ac2b92a44a301a8106cf (by decide) (by decide +kernel))
                  (checkedLeaf 358652992 256 0xb5bd424b672357242346467744b4a0b4ba475351635a516206c29546774203d524a79341b9289739053c534932953458ac4333c4b134d7277c382472c5349242b594381288551a525146da92433d87085e38266795234835b0b394a596c6661316501b8b47434667050f5284d307144b5716b5c86555a0022269459747dd3552 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 360750144 256 0x371247576464a78d314331c75256246ac78d51d9995034154b422876d5435c078194c70332c561a11b2e6253564196c6cc000532541005357816320a2080b8199a4b92f111d0033b36b2f2716a2275539b65c443f743521c156b0238572372d35b84a652273359a54644123121692622d83402b78578611793748d167a108666 (by decide) (by decide +kernel))
                  (checkedLeaf 362847296 256 0x3746584b783eb253a8742335493542581f4536d670630798c33425768819830405a2058433b78863a69977d6ca4a18a2824277975b81c6243738155510914433746454546a70c6336e07d7515c3b81556631654201b2d579f9a237410244a6b6122057506c61b6857437a82202355ead31c73e94523667623467530a99aa8563 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 364944448 256 0xd7640581e7c34981373764478400594c663974e60b3623234d42810304a98b24c735461823ab5a0246779713455699635eb1252cac06188b0c73504726c78781070b005729432675a562346c7384b9258387467c0b11976150254457124020118350683bcb594095249853977c379d51a34b5341299791281d1185c765639720 (by decide) (by decide +kernel))
                  (checkedLeaf 367041600 256 0x4683cc556572333803b893b6bc462a0c1436509144537a70583c24040725112657e2170435333900385e243305294114413320a24621330d01465354cd6b066143a241744321536a25997452483070916711a37bb46481412db5384427051241544c729d2855140157974b225560147ab432535907687d2682376e8926423b78 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 369138752 256 0xb859540c3837b4a0b449573c8a76ebba5b164461c145675311485319355357958ea195140d36664b13d0b25686cc003816236516758658527352b80953c403c52233c32532718cb4e625c51dcd32464a266734b34344391243543713b448c683785e640385b1cb30296854be0811587a332455653367bd142655737140395478 (by decide) (by decide +kernel))
                  (checkedLeaf 371235904 256 0x496bc81223662521338727962d89758847925c32640473771b628fa3826343046361532383564233302103525d75c14233091a84405623208647644873424733039ad1338521513645646a55365664336735579915ab803752211a856057e7422c40853532bad434da1088257707b54165b543682a203432b05705403556970b (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 373333056 256 0xd4837261ca31b7352c5bb531412c4462890b7d6472a1c9348c461854238125c984575944a362327c984d812a75a975254766558515b562752b4910346a2007a226583b341e743073d5194301562a447346586e289846b01d856350714b53343570325655bc4c4468413460755f40532580b824364126d13024830633b3b3d6c4 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 375430208 256 0x752b3643a6177781465a0155120827cc957993c4623b2094272b358651394335648b22eb94857477b14dd1d817b3661492c4874b0a223b3386224064278341a58ba33b82d7565086236954485255131452763a3b657265425362314bce6266792407232017b3486384c3611752d0b24768c478462c85632f07220b531a17d603 (by decide) (by decide +kernel))
                  (checkedLeaf 377527360 256 0x303505682500546388c4135e0371428989254032962a38631b94415103a63b45d2339165c3866dd9175816147133414374a267d9023160a2323423521066735467736a4478350a63833a2317c68d31739464826073cb66bd74228738367431483216c5e69214945525bd2d6347514bc36127628473ab28a5aa922472c5433203 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 379624512 256 0x45d686b7422936643e2493014bb2a93441970a862334833716046b9b445027535aa022b24806330b751c43cb492582758de515a2b756a6462d922bd636456111635e3696128a36967324663041624009a7b67757ec520749630193d28177d506c84ba734333256358113336b9979c8346384265256d94b63b3b91b5aa5a41205 (by decide) (by decide +kernel))
                  (checkedLeaf 381721664 256 0x2c5483e68459433c4969490bbca0625604b2b46699478a4126d5382626320a627b7545345926d0b0362992470930071594b28142495a37eb9b5181659297bc02215553867c6ae434b4664e53132463a556649618225c504028677341332883074b6964993c5d36b2171147861562584756b0e58a26714c868e3819b087b47628 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 383818816 256 0x3ba0b4063b3784658578d73b5b9b67d85023554489c3846038503e7058db8344ba06314683a4329972a9a261898b6029455a9682c33649583761384874524b36352c11845a4b3358162971c69450bc87575555b63442a28b26b048ab5d92692200a2b496c2421547578531c4455287444c235e65b57b3aab8773ca062266c013 (by decide) (by decide +kernel))
                  (checkedLeaf 385915968 256 0xd732d569838a2e1742a33264ca942373c377733131563651447c6b35621436244c916547149de4abcb583d6446da44754d33d5440b68ce56a7b67360b72bb45758a62466043287636369a603829564466a5822523246752017c446d7098003444c35634395d64e8033273528b647927284752e805956a4b77b43cc7563b87739 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 388013120 256 0xc500614247355b94b0dc41414745723a8a458c833404d543b4601d366905b631575561b1035a525359a059612180543c243079a333b46328c354255d2221232668259572855e66538819409439897443353222b1b5742846586eb933296b368922362e414344925c5588318c8964546643d92918b15155454042168552d2d567 (by decide) (by decide +kernel))
                  (checkedLeaf 390110272 256 0x45d611693c6913664946b69611333535e6755a645a5372b63292655b6a44676a6879481b42a1466b32c4678b147a568b851e21634a40c6414454c2c94432ba144c026706ae4c21979c849ca93e373b64231072a1498d0b5c9135b252122849343300a9844638261dbc3750526636b874135d146782727b541163139995b14c80 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 392207424 256 0x020a8324b26112576543b4a153347cc31c321555453338954c7152644a2657a391694b9446822e9c383b6bb0426d4b436704011345566714b565363c34406c21106552d6041344aa459679612910c5486986733c92ba398144d36964397344480885496db66312c38d6786744a6214ae7977d556a80235b9434a664a995c8274 (by decide) (by decide +kernel))
                  (checkedLeaf 394304576 256 0x35d82465157546385612807538496053106755172446c24676b6274a92652642702703378610500652767524a404412d162a731351c2264462313255841c3148335339b6b426473533b5408a63338b22687669886417516344019433029ba25ee2153e736735b62144b369413334285d41b66674d577154033734b215455a451 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 396401728 256 0xc52b6b059037023e37a3d8ea924650377d795d5666336012930b75bc79b5b43558653b8b1422536236311e1467e34b069231346483966440b88c6d00a10625b576645472064432866b345563a235836991635714a7c0942047a052326276492712674a842698524160415472466a884879265122808402358746468400737557 (by decide) (by decide +kernel))
                  (checkedLeaf 398498880 256 0x17ee4e42265441dd4235547a2a66a63246a6b6496b2363562241771475e37b4866942467c4633712a7799923649253a61451c56167b3b737928384663a13621842b754712c49153770388914bc37125725a324615432754159074d584685043c544c7a40d22324b4659427557613e251267845b84b4007c985778b424a256886 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 400596032 256 0xa5555c79cb7d522d64251221212748d0e0a1744231d62759a7a2422b3475a6742628b6844b2b8140a6008e912475422a2305a34114ca0881584429497322212c5b8146a9434b2504974c98249511666c4700475225eb856202545c2a78d63c50279b192d7709988a4a12235c96835a977425d132ab94101a7665433570786965 (by decide) (by decide +kernel))
                  (checkedLeaf 402693184 256 0x080837667bb517210eb751cfaa8186433e30646469c2ab5a997ea163b76067dc6ab2253436423624b09726c02599570b9386bec2d6c29304c03a46ae8a8d4b6332476056057054c6140e33482d726a472c6632d41cb784897b66132bab3b66147184461936b92ab65347c02351433e6187a32a2837e123674a440b632b325280 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 404790336 256 0xa130db87483413a4266bd4ada3645b437853b5a46367a35143310be2b3c26907a565b3b9a7574878457528563221b64489c2732988e9ac8077c65157c38387b8482cc8aab223a65428376126888abbd43d336657eec620785a5e4094e13791b59997c604ab749596576414b4d245249877425d58958a6e99971534c198a65705 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 406887488 256 0x8fb565544780032b6a4326fa5351859663257938994623340d37b5c6973a32898a7277875904443553494b945176b6739483a3bb48577d8af525c662c9354b132323184537402b24556282205053079461291024f32979507b742276a55b5987258115948321c46970246676072345649235845cb25466c482b8d16246c20659 (by decide) (by decide +kernel))
                  (checkedLeaf 408984640 256 0x269d056404049735c7cb444241617b09587b7a4a64a79143144482407458888455ab5ac54164677123033014a16d3c208122c05178548bee39b6924145b6c3a3d531a85437b335211975c68ab9c83555c64b85097730a4120b5134a648210532678654684441ca27a890669316b1512662844442835b49971583b533140128b5 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 411081792 256 0x95a36357566866415b032e00594ae550835044bd60b35323838b77308d223375b4553b78242d513a320b6c63414b4766429437353716ac51493843d03846221b154995525434753486715a123cb59a1064a22b3434754344b37a5907b25757625b354950414571771743bc77443555d8d0964c54d6342b58735363b6b9273805 (by decide) (by decide +kernel))
                  (checkedLeaf 413178944 256 0x44269586486195536b384687571922ec52a4258496734962459365b2398979b3383aabf28b0031c2447b2a856349680932045933a554211522334465e66d5943ad053a40527133522621a7ad69c842654c4b3d643435361232b477557215025ab0791358963279b411ab735394b74428495977122052787c56c7937a9c7c8684 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 415276096 256 0x71634d968c425485a8c45065134956462553f6369604324871873b365b5159b6262366c5b489457b224194ddc183189244466baa06b887166548d636575398059c46a7225b16598616b956dbd325bab196656499b477d05b66b05348c4e2577d372d494617622573192aa231282646c04020205b314be2049a0528f731417964 (by decide) (by decide +kernel))
                  (checkedLeaf 417373248 256 0x062a5812ab33a2a3236424934538897138193324d1ab0134026383534875d9a501b2c42452814321db145413227750113a255231782325846225269b27c0507d3357626635327132929c27a8b232c3b044415754673973458322067465375643907864152b5454a14626244674aecb2632a15573b202491804b65e220a71825a (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 419470400 256 0x54188a865a01c232c72d624441c3124198433291b883664454351877880504737177b65004121563418883268459184b6747364664d5335403a637b229a3a039ad701293496b2341329826a4531905403172726c793c94957158726769b20574524dc47764e5b24b55331da54366737448653136646364b8821265343b875142 (by decide) (by decide +kernel))
                  (checkedLeaf 421567552 256 0x679261535499926141b216642c71586462214a711b74a047c82e550334652b445141b439a5a2c3229c9567415a425b87943271d335c4eeb3b6533a05826387e57d82b32866323147ae45b86532334049e6c44234635249572b52135cb5bb31818b835554416a45346b7e938733388568db2753132c58ab7939504a324943547b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 423664704 256 0x6273d53ab1a97d24513d324a43575cc2234258b02a69db393084788523234b1b3403054369bb096455450526a174266b540f054d81b3c0a8077379304c5b44486713346155474475945e742889594b8981148154d0c312a596c95ae8957592641a32b63b8553644a92148a657b209866404a865a1586385733284732d1384235 (by decide) (by decide +kernel))
                  (checkedLeaf 425761856 256 0x6362b523144433e98130695595552726593735b124937571494776405b9c7001647d5b57ca442ac6150b2334a366377624631788a4ca5655bb8d3611b2321e383453a22743535c75520716bb1a8569b46966cc26266e2125a6906c3e8b663968e5656d4195706642b424466e7b97714833552c0dc9933925196463784737632c (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 427859008 256 0x625b187354c3374371424c0717a543327359004a93c745317176779d8460654425a32c52a2367755349446c52428a631547726438150c506902252309734b6526aada734831775a4632b89942985825b54948d4390533813854663c2d15d3055616245d4740525ce9234c10437c48914b74773025372706c16198c596c344483 (by decide) (by decide +kernel))
                  (checkedLeaf 429956160 256 0x052555b1864e52371247332460c634c6215a6485883b1b37b5853b238783232ae36d6574d5732541d61644b67416547890c618501568996354a3398483235838924b457ba3b426e339223c1363114b953733b9b35dd0656367327566368a544a69013b754a255403a897ba859048b4b4667166b347848b8849e1a11025b22b42 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 432053312 256 0x747364262b13684b70663d2c687052204d67ab49674841360411823357ab575b497341456b03543414e7893298a379393367953502358aa43d9e21561972022381745b25301b9b943a056a4a86a80587a506c125847029c78b2c26085174293712eb55008746b429396426815363d47312791885349728115c13753686656979 (by decide) (by decide +kernel))
                  (checkedLeaf 434150464 256 0x3e35163558034222248668446c11734a581113ec495287031102a5277242905d04217575421b535b5642d84332b4454410b94867695a37a05a05b847a818d13a154556526a1391b84795594dbb9653b360e20873927da4630750402b339a81855857b3b477225715302dc20242371300a47335513486c633654a452482955884 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 436247616 256 0x66d1c247027b532429ba2879026711b26da2036337474306c829a98e5408778411460b50c6d42262463840576706a3a37096280d444377866367a67d4477b4673251271d7833c35036726291764b33817a520da14331d25153b7235b30391b647b3543755042067d0942514c6811e0162a03785393654434925a425495c1a155 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 438344768 256 0x2854477500292a228565524c25787183d64553497bbcb844927d34bbbb732c12d576b2787c76113715b04914650664b41e4688cb5355666317c153691893db24ab178a28969c253246d11b7744895239833ca268b332655893328b9095b86135912bb624cca90983541805822889703594865d66b5a127ab037d3670e76b250b (by decide) (by decide +kernel))
                  (checkedLeaf 440441920 256 0x1c96b310685431600e533362e834a86a127828457a642462153d236222146a4736b13584197b672ad6253451550313073b32240177c344dc8773ba339435362d9272730531554b31833a8643656b12852185402340257522c4575348a28677673c26bb6235542a9846149509234ba785d36616b65353c3446e20063223532553 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 442539072 256 0x29a641b244ea8167b381102a775b51174273801256d2167184080c2702563c9267693502632459626a62337a8543800773a4224a562d12673a44023b425b323511a2667368d29532464213e1825a2893457b7143a045948c5798cc33a571954218829ba4306321099525597179034823437b089633386ee54e471b8848328375 (by decide) (by decide +kernel))
                  (checkedLeaf 444636224 256 0x4464357780cca0b3334754724e50aa9fb32162a245b7b631b52b66c12119d017778a37303819cad95b48564300385e4c670467a8563053266265584550242a33f063683513194636b9475367732b9320691b3318b947e5c958229b5723982426b575756547082723c7d336c77b0432b0838685a21045653345633b145653034a (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 446733376 256 0x33511532324582c0b34bc1b6977878740942612b541242088760a35329872b784a11957428a68b18745229a146055b5267853a390114bc4404aa31250755501b35804756a0b4008c9932a294211a21475368654b16305917523b631467d532165a30133d51239415035413642776243381427263c0b453945541821c729be743 (by decide) (by decide +kernel))
                  (checkedLeaf 448830528 256 0x455b1965a04871997457032a626566c2c6c046d7a674434c358737ba283988448d074756251486315413b7326405846363d190c32598115b193d49474487a97b6da5c432f92370b3842861544655e330411eb5266760a55694226696c293042840206362546832e53c54b2420725282b57432535b5674405d4935a274354278b (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 450927680 256 0x59a4657c427b70726324185380610d577391914b241b1b837427a63583441617a621353413052525396b551a4c65271662bca72332337c694578741028a49518d605715415aea337461cd23d6973b37458be7763b361371537232ac122045b69694558b54559378354831775258655215b32e6013649812c4db2270529342374 (by decide) (by decide +kernel))
                  (checkedLeaf 453024832 256 0x54380807c97cd0050626664b71102124148b6bcb59046856171274373ab54a22b31913734870d2553521c3686673b13c3acb481503539530a4287826648d37560925353893453831451b8901428639b1e58a549543877d8445050277a455c071252a25742d93093964b582530543836891b44259089375c44847593424732ab4 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 455121984 256 0xaab724570035bd325055555074364654226a8114465403d47bb4681643336a40982765081a44425519a1221142464686424a185948a046d332566598438115711386437d15bb71355459522a49532645541b4493369572245453b741748647548194898500348a4755f374531b82250230523642b627731e183b4b2964255a69 (by decide) (by decide +kernel))
                  (checkedLeaf 457219136 256 0x3633828273a331690415632d003366b23452135356327a4d2958679513a406955ab53b563173393154373a08445ae34a326bb1566981621739ec3a7338a6da6343bba65246a7cb42d33912b61a3194864182a7573122655b3443174942139f882385341b711683683855341443642c5253c6281b117e7826b4866c0e5728a307 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 459316288 256 0xb4244d463820aa3b5233622532164c6e25d499b3293258487c5a46210876739394d336240624175037587717072bb357b350d4bb4323487ab069c3052075049420e9525529453db00421c7d7801eb143b0414b776475544288d18521372533826540432044932a813037414672b744524c0258566237a931a5456a104be50173 (by decide) (by decide +kernel))
                  (checkedLeaf 461413440 256 0x4146b63555838445121c12a1121330643d3b3134b396362628f412a042974314804a107e78433526467032307332188b1306240c8684322887db941764ba66778b8c34665045d5432260b03133356b5723bc7693b51a3b8d5969283409939637335306953357660a689467530226397306a8921025a1498e85b54560833ac753 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 463510592 256 0x9734640667556424261a3416521daab413362b8842425435c650416a010ba184552a553d42a7b75a768058940562494594074b4179b432983533d34636855068a48b54747325bb485a57864b584b955304b840d59477e5484428c4567605d1476415406185a979a2730a46434b8057693b3ba6e070cac77b16223aca30a83157 (by decide) (by decide +kernel))
                  (checkedLeaf 465607744 256 0x862657746866140b86344797423757297795a92672278b3326916277d655924a34128bc6814714521868299b21135184d87b25787626bb524273a803108168664ba8487d9c89143d23a42359600012b764239534a42b653b27b7751b7153161063263366a721963ad747496b6c46229304635d56ea424869c627072817761524 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 467704896 256 0x61399a4874c23543e87b7c8a0155379641d862580ab16d839216663423747853a3455ed946d662258628365949b4250781397238740578656383b39575b92740b5363e33e5248050562a441ba4e0565e55a9243a43744bc5d140584374465b5846247733794261742083413100355b37a1948925586350842771958061583851 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 469802048 256 0x92969c3345783543244b0424b9560732763205778651a161285249733a6633ab4a99653775516330f633dd9236322883884a58652c028b7465223425235646b12b289987736620442c4387166327720706b32556c64677cb925530051676406365b174b6cb38c6d0969ea625b28327321b35705c774658034770165273740ccc (by decide) (by decide +kernel))
                  (checkedLeaf 471899200 256 0x28d2450372d5532945d3083e5443854659a2253513392438289a248a33c2743857a852b99648840824341655b34b5595538247811668162548331343d337b707c91b95674267372ad8222075624860b71572535d48d5686164453437993c84467342849745258223d446b36b8b811582da290914752d86146771442a28378c42 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 473996352 256 0x74b12c9949365a1b3067c6441573548836455e1590b52b53434e824be0172422b667a92486a85a6b4123a2b538a5624e2417b1b509765a78175325fb616c525251122143e157357657145363585854523056d1630c573257b707638377053671157a7886107d2857042a54460416415813287874a7568b2225356a4a62251875 (by decide) (by decide +kernel))
                  (checkedLeaf 476093504 256 0x52e458a56c53241522355275272b6855128536308a71466752728beb53730ab777482556698a60b3359a446169612481444986b36b2b5421672578425276402e3145037256445492b21b4b656b33625755321b1a1b512743a2b4d59051708255659645a36c4b148d2394835b1594242ba4066a02885060354669c4e542612178 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 478190656 256 0x96dd1683a641b875738a5a26054745149575401416621934933aa3871642f66626432102a63760c514377d7834a52823443355e18a1b9b488c33255b64ca431a0615125bb42358211a565795636224e2b5d988bb6495444b035b40570473a75056664310a00949a2033828b4c2d8416554370233055556445ca2482c65a41050 (by decide) (by decide +kernel))
                  (checkedLeaf 480287808 256 0xb5b203787b68092743a06307a07223e3b33766b42a064b5b2309154830b5552385a85235376a073b0697343434d5b4245db57921812063626b3b0644cb7b8cb53b89234052157530a3ad4d62990863473b56a19b4212c333732899423b84754553775445623215a275768195b48282b7d33b97257387e53b475f16042189c465 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 482384960 256 0x64133c9b58952b377045458096255633867773ab363232b33314256447932030512045dae5105c7b415a57c56168225192047a623888d0696543265e2133472824923435d16353059560465a58165684211a26bb61b332226649340abc4471b25b6784075439327644003376508b619d754b1832383332147270459176c28328 (by decide) (by decide +kernel))
                  (checkedLeaf 484482112 256 0x210557574774289034653d60a7917272041859b0620b22652a725550044d6634c444642b40819e874334732b5227a8a42635c690422629a68b2335587622534955535744650546207346a5820f27ba415454b5b51cd796435714620392b1c86823753822440307868338d29a833588865aa3492317d2ba1864274e62b50357c4 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 486579264 256 0xd8d2b1b6605563b83002450de466058428a640b41304b83953c3777746b3b8bd16538505513313c2e4c194271316b443124e373a5b351752163587593b527400a169c30bb819533d7247c6517244334035227284b80579655214e5055a7b3409e26474782b588717992316016b255736803554453c70a6353530b7b6244956a4 (by decide) (by decide +kernel))
                  (checkedLeaf 488676416 256 0x6b0b7165765422735bb828c269331a541971b0571555a381240b54365333249447314264463cd5347544547265427c81098e87c151126c46511c73542374172339067503042d465b93110be0584c704c53692473376450224740846e0635762759268926d64047462674725236049bb595685d75731b65918725314403183477 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 490773568 256 0x18a193992443b9776983662801659b5aa93043b8127537a6a7d7440886114875233076619477064610e335c423a7338b126726643b461352135eb874455474376c7cc2395143602334e2c159223d35c37740ca922b2b5b55241c1b624ba48205566566293336505d7a4eb53c8429274b4253543625012096b271411d34482627 (by decide) (by decide +kernel))
                  (checkedLeaf 492870720 256 0xc35b4ea93610061487170c861a17046249499380930e723a921318130b55798413305b247966b64137652b48d4a5ba3a35ac06d34e46802336784760b6b33777bbe257684c7271d6204b2565224051343553b2801248b5478723745cc7636ad7251b2a510a723b5564563667028b307237aa927b2c2ab4472785b541290b54b3 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 494967872 256 0x79c217467461520a15865bc9066b3b4484a9b6752910a39520304306160662732708c4651963c4396b1b862965044362119c557470355361b3aa32662376b4c523b0130123a26797245a4424336658a5520b645816455894044212806532870909826586baa446358689562442755773848742469b3611c932c1213866263a84 (by decide) (by decide +kernel))
                  (checkedLeaf 497065024 256 0x3537744556045ea1445859b144952322650e8343477b4e3529245428678586c57a70c403425885426174068bb57235795157605942a4c34a5d11b6233bb647874d15066548339a8536073392699a43a7e7a5d15158362b64939c2382728631a553a5345366640551948123870767f947714546487a63312573b3033734d50540 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem part1 : Covers 499162176 1000119360 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 499162176 256 0x41963644b0449811253d89969abb06c82446621555452457342626b7c8a9988212604b387861117768846b442a1b580b3bb44254042363510d48ca624433486292d77a26332150893d20736875323665994416c2506575093b51841a1226960657412656518413346565633d365a8e28532da83561a3554340569213d2866334 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 501259328 256 0x53bb7c1071aa0191c039202660674522742546c5847604d5350b0669c825ad3b11157318951235b29d870474b4a96d431b7764b074320225463234793a4d28bb524729c7213581297c55641b613845493ca276ac55544a27917169530053b6795227427938f925460b666432bbb520231564c3277102d3555c25361a438635c5 (by decide) (by decide +kernel))
                  (checkedLeaf 503356480 256 0xb5b9ab449b63a15331457779027a613452b259907615b15668643b40907a8547067b25e75b36104a808312561394235877654c12315363844b3192425679c285b62d8738bba310674437bb681475427934a2b157404a32823a3365312773b2aa54bc6284629342545cbd583894d21168d578116045534773619180517a34c401 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 505453632 256 0x32e508250036363ac705903899563ba7844cd2249791d46585d31689c7b06673a42791a63d57a865382b17b1b6a355417239e0754465559013707bab2672234cc29360344817762773345b76c057458c1c4099150982500d8516846317b29522073a47c30927745d68b2b65428407a4405d544192b1332618266474b21529b13 (by decide) (by decide +kernel))
                  (checkedLeaf 507550784 256 0x5476d27616450307b1959b0063308a554b3632722238a75a44496482881d29b36754150170627454e8712172a8832026c42a4494476c5321493b13342c3265c21cca3bb6662580779438246720c4b4a12379022599422652543c534d7262919c74760a8c05d7a77362ba8573953c412357368907664208202c4260a8b153d7a6 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 509647936 256 0x5b968642b33db57a806de4880486d72580760746863127342669b73436042a894633e0547359f053d5b101c73305cb23502370207a195293474c91664792e618326647c7145c57163024d51850a22955637588d679752349103031634d886443257a2565a548055b4d83d257237677934d83a74255aa18c5d28e684777111932 (by decide) (by decide +kernel))
                  (checkedLeaf 511745088 256 0x4c15d86a1257814421614928518831755578e85592a116b33738529c36654713131ab44153234454091b45d58256c51a8b8e2347694a1614488285382a535c842b9152e98465586198235720a17ad423803354514458456993158b155677446652b51361563c8487252a74d47543757463d25c774702346952b4794680404237 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 513842240 256 0x89125a7a76d437e4545624b4732208222263385a69c5ba512176c61b44592969967c7772061952476711ad3376426e78ba8473d344c17232658772c4386b62ce325160855634420493373436685258d5a4913783b16a3132b3b0514674657374341365b23328d3649024a826432b39793b954b21230688b085255974b47c0c66 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 515939392 256 0x021878dc56537133a571946652b027c765461424b368563223a4457b11c3364444b80410452463102954324b6fa2b748e9842547a940560357588da034057683904e766054b538632d45255c4524549891571bb937934635475635127945b0841140a686229b60374ac3c6939b9b43363964174424b54b466783424030d5109c (by decide) (by decide +kernel))
                  (checkedLeaf 518036544 256 0x7fa440774639d54c65648454647a562e2688532c83413514410343548b56bf003072744056761573a467341230b7230568271380a35793b5e2a387402e6765e34e79e132b39a8d29656180a280486c2cc86d283262a3210b16c9a8476575684393451469a8471594ed336240486812133d7914dab9a31364311bb3333060481b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 520133696 256 0x17378d5372386967c7432780464b3bb07b6020602c0133456262425a5410d757625a7579676d6d5306931cb4a06363173343b34442021328569bd165374de0442e53a5183833465644a9a483b0c624e8a15a975c50b80b59b12097882c3789731443b2233243531853739263653781412c52b153d9639950276b3a3153625207 (by decide) (by decide +kernel))
                  (checkedLeaf 522230848 256 0x5a7343a47345573f6e70333084595270367bb036171164473443d45931d1a75568b528950892162b8a872d872b34405228b3bb8347451431338cb11864336ba711844265c474030732b5393a7275b6541345019041801774832748cb8803c3517170722663b735d6de6c352603472c551477b410a60a18664007565981363158 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 524328000 256 0x510653137454c98c6442b55335b10f648ba8615b28820135930130e74c95d8357049098099675b6b43048731630762684468db412a6f44393b533ac1bc5a0648272545676a484407c48743373941284658d55798494046e193a231e91b6a43155338607388d187287a33b27cda6126459705e6a73965811c86c036a3081b44e6 (by decide) (by decide +kernel))
                  (checkedLeaf 526425152 256 0x2533576c1168935755357482566832436774b36678516826a527316080da772119b117001326d67019b84643939d6228ac2278b5f8741869283060a643232854d45026b075c6904b6a7282b43a4351a7a7133332326b891a571573b4869981b75356d8e385244424b4d2d5042d4519674948637865e43852707511432252744a (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 528522304 256 0x34735a552d4b0a83d8a534b1381349c82061d34f385d4a8c475856427bdb085b856be47354504846a6a8336b956b7722a2546a69522b71a85564a2504b36543458c6a133a534a82c96368126113248423b08243131063336243822b655260605882854d8627227c6305a1542448321c2a44283573364464b438475a735c22127 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 530619456 256 0x45050569424632868854b6434a4333b1383d4a5584a74638156234544766564352561a54417772bb8532b1688c4db5a200ac247bc82ab1260ae3aa8355266598969802055829062d677820c4536977b25748a4b6575686382a58632079a30382445d3a75b579208053bea6b68d316cb665675534237245179bb3961422b5733d (by decide) (by decide +kernel))
                  (checkedLeaf 532716608 256 0x21a075073d43b053d3362c10303aa495458cb92269738aa4355a757247d62401349017f20603276d412b53c5b4766350d0a4a5520d75837b24508970c96535695325b2633374468218321b56503d6435d60acb6e774454334267274465934535600751372549a0528184346213c425065411762db274966635565a1a23025752 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 534813760 256 0xb9751357ac5ca354795977537243875b62577202270b7094b3446184933dba22264076b41661085663847786485a03633483273b5b55832561ad5a274ab8038474645677d6924920245aa172e914712053b5a1c53c524919642d6a109301c8b031343aab742e6055485635a48d266527ac3106239890a4382bc664e652472665 (by decide) (by decide +kernel))
                  (checkedLeaf 536910912 256 0x565e337443474268535cbabc02ba402558b5b4c683563a312a64b0bd236385e00022333197b25377cb9354b45633a8c3356387453379329849214a4654a8367967670551022797c2a520688012342b8a7a4a727221a765634e32727db3725484811502475463a5125721681c96563b51667352105b7881164371429454419777 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 539008064 256 0x80be3385343a19a775af36151783815b8062657b3945366770d0686ee7a4249167b3478393167c00354bb14ce44d452a6b238424052197892245122652286b936db23ea6221a3157db3b4c3594d4585c089649147376bab62b647812d74b9543d936333c7864844285772005756c2a79a6cab57543924662a335053716343200 (by decide) (by decide +kernel))
                  (checkedLeaf 541105216 256 0x31803ca046225556977456596a549c223656531a618b7363154a9379443247357917564d38833095652797c3524743336e577b506963a41998c0e756b45006303ab925856163285d8265525852014959439d564448214b82c2c309341920be2854293728993530b807b175255b57202522964351487762849485d50551798457 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 543202368 256 0x4b155abd02b36c5347b401a9e2312b5199061043835b7418955752c61b8477a32a16a1b58bac6a359760355191844442146c25acc3434576740088380c1356070585957721d7117d86ab67b6b0112511c4885025677774a4704577a4b478956c516b2155c46335c6249777442405257452a7241b948b9473bc4c533a5082c3a2 (by decide) (by decide +kernel))
                  (checkedLeaf 545299520 256 0x72b659d1652b19203523b88306b35b5ab19353c4428524b07c2120665232540973355158e066083c7847875741230b7729235547d532856323936a65356125a761e305935536b6963459bc0d294134ab5537656b85a1931b4844665326631b19b497c5044943399927823560765ed4b10c446d51ab55733067602259535140a4 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 547396672 256 0x9c4d38bce54696052a4b4c863493504bb1b2c28443ae39aa865671633895232ba240557626321d8694c46590c8b0333a33d3c15512344724376605314487534695549ca72422a7349c203226640d433b40a4683721483398abca868b4632611c80977ca43232141d763c1c250120206c6031636300c532b69662098b9c733a07 (by decide) (by decide +kernel))
                  (checkedLeaf 549493824 256 0x4926b280406863b9a31929b2145ba6c3938751929a30d0306a49130aa74767327417334a74334794583284713474446286206b95703589562356a394a51243730938cb1f754986c4bb2853a1d50a3940b761424da4a047b2424a81721d641488b04e527bb3749687303559d453189230337b6584aef1717c65683364925a0952 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 551590976 256 0x414d294cb16343859849332511632441e7335021b28288242c3664c345163298c286754a35389739874756132744023735890629b981323a962dba42954a35713592684d6cb457b0526b50553b8c504648655341237a9036766cd66368346521151685236d874388155a98605c970a6949b6a16408633943b2923e27d8385991 (by decide) (by decide +kernel))
                  (checkedLeaf 553688128 256 0x1535293b5ab7353110345134473e142550734b485f0864c962931864381803713836280954a5a3b2596226445139b55b309096607762743f297b20b2533244443691254f3cdca0316897c53635d51d526d728003b4177b77343b5686b30637a4743a5544873ab624840290824422dab564611783335993426b2b347137741366 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 555785280 256 0x3b21a50244646296b593775278bd7a61b482b43225637b6718782475859b3423c7e8933412b657032424383a55523652d939e57ae712636c7a7472463ab6a4062353a1b09313b97740ad55a517617252125324c7594a18d6520a7938c52327b42926967d132a6771396437833457836b05927b67bc823446a3449a9757559645 (by decide) (by decide +kernel))
                  (checkedLeaf 557882432 256 0xb38536b52593957074c10346a977246b2b334510543965b9e25c788e3553d23974636707655633c8905ba6655590d75293576888320342c84b87b50252eab5412712172343524aa72343452d677b4361b899b8473432540ecc743b74b76c144cc7b6174c5923375cd016a4d13326800423853376354045110085a491345c5392 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 559979584 256 0xaa503f3385335b214224bd045272011a14c6586b0766536b521505854552178547560332503652153d0a775032284977169734754b324b14395822a0c909963475042e90647a908307714a804524350e406497849e13129536b3bd96d7d6136221216153585b0027ab88349593dc3d33882136b646740a015a9a6b14539b6253 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 562076736 256 0x320ca054667353a18951274164b82c7475325720266304413330538b3076c0468b1453a796628c45190353a185497436445616356495112474202dd3325b04c706274456b31b7ab55a827248545bb75307820c8a34705161152016953304d553e04444713986b87957d7372b591a5a7e953e12c91b782032a53c4157b2b54138 (by decide) (by decide +kernel))
                  (checkedLeaf 564173888 256 0x8647cb04146715183558714910b75275143b2854523794a0410cb756b332bc2d033748a143abba6668a974249aa31b0342b1c88113075b6534524b599230769e2406085c766302036652a165eb2661504d458286e51e8348299490b30a7216326926630570669053686b82b1863544317307148527c677678525bc86b865bcd8 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 566271040 256 0x2ca6d46c38403c53b16d99a390097132960831656523727644755d91b0224c52635475b13737109551d4455a5c234331b021816b507c2e6a369610068d262136b74aa5493236833d36650dd37178413789438720a8c757ab72303483a153192032b33397097ccb9b5d647052d79a43211111563454517731063320316b969889 (by decide) (by decide +kernel))
                  (checkedLeaf 568368192 256 0x455345192a06133ab455b9a61523d881c31674574a28bb597432e8653819013745724ab57a1477b6c1c8220c38297534c31953788c27425d27633b742152bd6d379625098103430885a1199616604544414214aa46b43336692da3671a4d733541122102530630c839989694487852b33465167b248334644555434413829de4 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 570465344 256 0x79223174567c3a7015866f3b833d208ea363445152770a867330731241a4439a4485273183447a5585424221841306367899c338637020358620b9d7006831bba51bc3c69653aa3da259866d44085b864555463353c6038255433b5085bcd2013b1a4233b505a5335725a46b294025ba76546b549467a0a135963652cc350a38 (by decide) (by decide +kernel))
                  (checkedLeaf 572562496 256 0x135c9c634319252c8694004d006153287a0524c4a488a3855512526a43374ad71390d1ba504ab8624352908662c6ca4329d960c453b50736348968451b6815046e35103a558186468265015a31b36b453742580a24125354296b856d47433145663993063cbac6743712ad2472473bb415a366e6438213423118b24477644293 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 574659648 256 0x77446c3f3b635c8202b2633834a355390676b335492344a12b924b031b55d978675e6742207731b3075033d436a21544c5727455460098a3aa501b20d9467238102464582564a924647b93608807a4d667a235284a51a8cb36823a38492676045564343668134256764368346e65267873a1b525644240384538687498364c39 (by decide) (by decide +kernel))
                  (checkedLeaf 576756800 256 0x4567ca043431e321724218b1688a63926232878a48762448e243ad6664466cc3514641560562d0362583518b019243453754b4a37b80280bb445c7217d469a4b4337aa24c54c908d633354245556523500294c99348943c25ea21235348912c7b2cb5665e98a216b335232b686315342863765753cc332b277b22544b645048c (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 578853952 256 0xa843db9b449451370a85a9274a838843692667323a65aa3c154983ba82729213ce13b478562421d904029e55346346b96484814418952207ac2a65434536b6b8b195421851d153441c559237ca55a334c2bb501b421243945296335b507022b66b2845a87f70503a26c931244206b6032c427cc84359cd61305610c6b3259966 (by decide) (by decide +kernel))
                  (checkedLeaf 580951104 256 0x41387536aa45ca4a2730323442b227154183138173cbbb25a94ac35651843775aa52b470a402b0b711f06e46544a1d3fa04d263933c75d64e6922e647055944c639a1674e12805b89156cb35700a3123b201923698b987e726308a3071d7014c3749643a223b9c2519133b171924540a2335126234bb29b1387230c433145529 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 583048256 256 0xb915225486c5376397804a7c3b5042442263226705b80b617b71271a645a48040555c36800b43756c7427943b6250274534b44c4b80b36534423175314235684436c5717d2a8897a772076a25b35e15aa34606668bb4bb611333ce58327ab0ce898410216567ca43db495249569359a63728258546419a67a5c25368a7c652bb (by decide) (by decide +kernel))
                  (checkedLeaf 585145408 256 0x633034563060101ca40536155fc2233e9936e56c5667d349874a8450b38532b75355b696c71828b22e456582297520537463854964678f49b27541451b548b2813126120b0438453864e826b04a18c55b51b474764333663531513131876228b5671646403b476066c69c1215b1c4d1ae204092b6418782b47b66214962d2084 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 587242560 256 0x64573964de620c63b0807116662b56444458bbb86438a23365a44e75834ad239b985962205b629554a1036232475557c959621aae4d53b7827065744336651833466234021502538bb9b2435c441633ac6d5446653a64064734a41c35407528447490315887cc403477da49c2a769213c6355b58a188a834dc77571484490d35 (by decide) (by decide +kernel))
                  (checkedLeaf 589339712 256 0x942446645897680545ac4d8666b741141024173557639b84551d4849603bb707833628b16b67665375536741544ab42132062a5470452603bc37d6833660556b9c3c0436c7998a07037a542b858c4162c52674886c4237555614368107bc90076336301b219686425b20124498db03c4d1ae94770235152507944716a1005b16 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 591436864 256 0x059339138e7b98c249382e06851457d2340753232578418444b771337a3d402c3064b522b56a3382511472c557b7260321dd833391571d9539215586a445c52967275125534672d34363614f45c15210519105186a64d5bad268b3b976357385b65334124365301a58b26a2675351a95748236096a91a56b5159157461198a27 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 593534016 256 0x803234d18c3440d6d611471165648694a16024b4b762562926751017563c65029930a395838b67c4938452758363132281b06d59d73c3a2112929068d6ea8331224910022366427ee03833933a9d3159a5d04968c90859773b5576a6d4a3ceb30e146e10a194315806235454c572587235996b2733a266029058421748357643 (by decide) (by decide +kernel))
                  (checkedLeaf 595631168 256 0x56638247b65073914a9e396a128504756b165629d5a4633430366125937607e2e9598a7537a6396326714676b2366444594986b2b02872556566769ba01b761c2d27d2c5947a138b3403064b885a404116b22d6562623b359f8aa7344630b43a67428528b3638334359446c3e3254026702550a670487937a5d9342544415414 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 597728320 256 0xb918316866317323897664392459b9c4662173b65463445158c6a562c131b006a27b5ca21b9942855242937d645423c4767b9c879554421567443b758356a91292e48c50356629244311337632417b57747c13911b55b797c57383328a22583843955a4034a6382b932533435cb354b790354a1247b7115922a0572be6447626 (by decide) (by decide +kernel))
                  (checkedLeaf 599825472 256 0xe825535526284b52725732d536b443349533440a2873b446242245596352794462a811c4570331703739b3351659e3201235ab420722a253748172425233b455d727466245725375a7251a487b8300008b634389469c4632343155a21c2aa4c0e7b562888822450a37d89b6353395ac67543b629166b3c15926369061364b248 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 601922624 256 0x53455c656595423422388676437aa4b4a64761840c3d30b84a1b2477643696a280032844b8a164903d37a4a5c35bb464d253e0734b04903a21d3365437ad1612336363a96555163142aabbe53206e852b830b5534ac4843ecb51b430216594575c36468148b2ad3745524850a15b0639369570a56b6a8532055aca0a124b3b45 (by decide) (by decide +kernel))
                  (checkedLeaf 604019776 256 0xa06346421a95037754237291554024a022553044cc1443dd046268d486c516135680678502272f27622b5c4c670234a80053e4d6845ab323a75d8639a393379643347151756a2b6c532972708221712b63572804670a5445278b8a3362950246348650097976965790c43652b523c74702495237452013830092472d13855b74 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 606116928 256 0x28845d02716537947414465db14869eb34ac520b61217976c0681b5483675314821526a4d3284642ac712233b32488db49516592b386029445536035232665722051326916065455288356bc174b76954280329653db748871612c1b55144504b233b39274a1428212c04104534044625146040985d496636337038c45a2a4bb (by decide) (by decide +kernel))
                  (checkedLeaf 608214080 256 0xd40481437d4755444d4160215034960d87c246025d25e8b96303a74b4644ae5804403d36c2da340313143621062c34960868b6242d21665244a53860e574b1933521c486447457a1b13c9b95504404686606799055d3a026500d35d48307440c663a0923601b3201a62d423457a3043160a1da24792679422403a80249664742 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 610311232 256 0x47b4a1b13037bb6034787203d70664b3262075c42b39cac15e13632859751756516436436a8117348b3d356624b255932111643c4267d7344976272683544745821335101872aa1567385ac7a4345495604132881737652333b4612c5b2019a47362598658597a23664362496253d74a3496977b96225b13644447e475766920 (by decide) (by decide +kernel))
                  (checkedLeaf 612408384 256 0xba34358a4c47447822912498556b9a143225ead7d0bd2535273f755684b5dc57547c72619209a83608436663452cd5925a94c32a60a43735556cc6c5490178a3297430c5395021474098364512455622890745292493072a8b31465435428835b07b74c45232237d66138555530334813606402b8a690b358355143522123546 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 614505536 256 0x4aa125711b414432586643881229d739a264d996c26bb900797c15a924b56229513a3d9455c745356134876263be468896842744a379d558204667321d816bb4b48a52c201442f63d4543542515439c333239674686241a469046d612576d9a4444540346f57a5679953b76465c414b7326a5b6a3b2445566820ca68c6445750 (by decide) (by decide +kernel))
                  (checkedLeaf 616602688 256 0xf270202b22b3b0a3529533a387d83b6147052868b4827479b43372504a486742b98367476614269b45432401170234d475429cae170632145b5951734b9452514372a228772cf765308474cb18197143b57762516963463715370cb197b2126466411676473c43b415c18a4355423771366662a185742841831164e1a786b655 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 618699840 256 0x7d702db2441808737a546744bb5146823bc452426914412367273ba45a333468a2377040412b4ec643b3e466939474c9487854a0552177157c14654c34633b483da857425273245b12a74b15ba51007225a13534a2e39110203b5754b05b6563bc475332548134199666596533242a5256983100949954b2743db68c92332404 (by decide) (by decide +kernel))
                  (checkedLeaf 620796992 256 0xb01569911336b65a46717c062d4764d23472d13b37723444e31705b1b685c67ac364c8496b79aa63615c2727026643335728b2864342874934d3436613862d62a5142272cb836c04973265422d5566169a033634b5c42991c0c226b75ad633a3a44414c9851489b226161674924b57a5344b452376607b0417dbd61329c96366 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 622894144 256 0x20436ac1431b20b973440948096a28273457b278464655814d836ac100c34d53068d62c84298546ab6d544244896d93674d83acd51164118708532cba53077d1a2894569461372658902060637b5834146a34386346cbb67051243b27a79674eb3064b17455a31b30673e462a2b936915132258674a54670403422490a81c255 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 624991296 256 0x657247a908564800135842005b3962d3652a3130b98679708259c44784889360741a8559f515d2382681516b5744aaa21523351119126dea743b1ba352c61b77a392176465624680440c39ba5ad26ba948004d645b21863b4552323a38273b974193163160b519b551162225446e422563525494a5640516961246358b062413 (by decide) (by decide +kernel))
                  (checkedLeaf 627088448 256 0x6234055a5306608631854122346b223d385463945738688b65b1304a0e88b5843249147a8b256b11362a58443f4b039c5b453664352422235847757a9d21866a778a2083284a443a3c37315b1134157969c53a572352829c334b6417e46251f18644a9284f500a9a73b66c946289b59753442ab6025543c5334340e7277951d3 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 629185600 256 0xb70401a4107c75b7432ca52155d27c590479a228603521a49674bb3323447305643334b51687a553b4221609240463b3006156c187354524071245498205c686497a4747352370265906bd31c4705564d02134a446d4b711aa636482364044715a52928748545c544b271226b3715a25573d84466a4049533cc30161267b867e (by decide) (by decide +kernel))
                  (checkedLeaf 631282752 256 0x84ca40ee9a59dae215b4aa542a52045519d162d63c67adb522301a490931cbe353482c645b455bc815657b2498e1c1685864736ca1652d67e518a0856360c2d7564d76278359a7265410d948458ba314b933475939ba2da1844b7c652475170514374042d7030236342373a19b076656320d634553b6b5b2d64cab4342c03451 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 633379904 256 0x270542e08a537b2e47b3d7077c7294b935336707063ecb32d27507944405b97933b46676293866353342922834253a74b2335b866763245c8db642d5800a0222296219397947348570401c16618a8827cb0621716665ac2072834c32b4c014a8213283b5783b345445533134584201068e046417308a1401354a86cbb8622243 (by decide) (by decide +kernel))
                  (checkedLeaf 635477056 256 0xa7c932b848082470563494b7b370768541bc548559c04063852c041876445bbd5653526a5654622b5268069931745db4163241b84889308c6143a475194032583356bc8ac2101435458483733a777353a73c285c96415533b72fd164915336166335a26159a32b14894d777b48b10b5b333171b310d3c7427356d41b65033224 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 637574208 256 0x228cb9a6560d77871516be6b51128555496288a4100266373ab3a874143701495682b426037b2477075a6c266306d5b2501bd217d045d1b367c12e04be5363553893d0c66b5859138846e599421d44005b93737b6a282ca7801558ca4625359baa676b562671707284798135666241272d9a033138ba6b7926b630d382744478 (by decide) (by decide +kernel))
                  (checkedLeaf 639671360 256 0x6544130629391572677a5c53313031436256742298187425a29114128234620b568c3b91639a56403474343ab004761747578963234644b47717251c57727a5660344d5830450539b548815b67bbd5771089b5692424762881b6875687343323795206900931447cb558a889326a7d45c2a4e656a6790882555256531d29ba40 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 641768512 256 0x2b826948806005233c864204d926461435526371b3533a7553b17541c3846b480b7236ab642a412ad55a595539623b4308143a313698492502a42113575280854e29969140daa3ca622b989559449767033438620c8b574a3c838620011336089b35e60a06536b567a253333371c5a13b315b4a620414467c52b72912592b49d (by decide) (by decide +kernel))
                  (checkedLeaf 643865664 256 0x78360698444023be827ac011c6946549735186694709321273d71364535725ae26a660030b659d04753058995a6c8d3b4934a02b6a078245c4894b435aa37287565a404b1338253396b722253a4a52520bc1718e68253739374209964522853332546b32c1d3c54697ca23466b03254a5364d25b632856a08440bea12378640a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 645962816 256 0x9825316322488b15591a6d61468631c4b30b24778336d03552261d6c1786565b5a866861926c331e556d758331a364e55483a42473a46520264468533943901004bc805ae8037c7564232841541a244754295607184297210663b16532471595794b5001b35c45772303863d1545b3194727563133640cc56a9562327846a48d (by decide) (by decide +kernel))
                  (checkedLeaf 648059968 256 0x7b93075614dc166549428bbb5c0a72785d0dc49c87826744a3246305c625b73cc65741448154451bb646b81044b0331782c4ac572986714633e87581950177950884561569537694d34d15c8311423725405c5855b3575cd64227c32564326d952842741c312550a158453436502ba5492963c4424651b8204354631b0b40465 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 650157120 256 0x226853914575b3ac74144603b33557c584b9548c621603e347c246574843545323075a1040582ba9c2d17329694c382431477385338643251cb695a46574436b557778307595732d8b8572776884bc7543852d56535149644bba86643724aa3b3285832b2435371b2bd624b277a3b9b7355935958367503552355cb135734245 (by decide) (by decide +kernel))
                  (checkedLeaf 652254272 256 0x47b96b7c530734e197575b5544ea329b9a09b855638844610366b454478b5e959a465267843695174940392b4c745e34326166362eb33643562241458621366361232a38122e383992b786606098ab164c24104802154c733769705b04465b680247565535569e2b526484752139265035850a263626232508933a2447762c77 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 654351424 256 0xa46d464ba05820d23b69863a33153678828a740189775318195492984c3056198d228a72645110494b16637655c9337ad1534615511577782725353472a85a5b40509db57a2920563568729b035c94255a6b21025387b954a8426a855e355224c2566a4592253d2752b603564759aa39602b8ba3cc3222a3429945476d1045b9 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 656448576 256 0x395002ec4322498122526a086142430855165315946920673358254640515556b44a6155753077307121363a384b64213247b25579a1445131bb4228a131bd3f4662630ca4bdb445a5569499392547154482bc43a77428265341653d17c37435b36856a6363b8732dc1a2b086b6437b2494471d19536649b4140032a58208492 (by decide) (by decide +kernel))
                  (checkedLeaf 658545728 256 0x8736b6574732885682335782930c358b77d8143484650b6c7b7a0653463a61403734a52809e4152731b2c094c8045c0664623105687b6a4288c4577372b4e33112627346b84b1656a025b13618a966d664f08745710744393859363131383b9980908340461d5603a79417782477548b8a83696b270b36bcc7d8938352552575 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 660642880 256 0x151c24a1405347175eb6259a408208269627814aa336c5d3b716c4c56e514043506024d32252ad663245517194117906b62b04374a872294c4965567b65685b56a6241752281366564c3b92ab305423714785242703c4781485842408842792a3d64c185a34a504ba0832975ba4e683ba3c23d123211b3a1195d245377375aa3 (by decide) (by decide +kernel))
                  (checkedLeaf 662740032 256 0xce149b297b0861e4413574405993976a0b24843876957d4206332b5ed8246b86227565c7411cca917c594273513703844a86aa9f01a660e57a714433433794268406748cbbd8b054434b448c5408011c47b5b1939412dc36652936706855300248b5566b672459294823646c1952a15956553724b71a26315636c5b587380bb6 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 664837184 256 0x12505356a35b9953c105580464d72140920d9236a97123033b52c3b819b96049789571e2a780b575a0335d4468a558dfa2c37087a2ada7b87123a93107885620547547ebd665b3830be154d455945a50786de67324251c2513234423553989259355e21730362225751469bbd11cd44365766c560573455285382142235754b1 (by decide) (by decide +kernel))
                  (checkedLeaf 666934336 256 0x5545391a46018b7aa9288a654c2b2721364d3854cb463238b5b5758c3532222685124c14d522c773443a780482324c3a048385ab8744465c439666357896b24955935468c08ad2d429a5460646ba6a3878584525a29273514487447345357c64681e32ad75278d664433110585186b552040456b7bb52022c3773178d6362387 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 669031488 256 0x426b378b33291836b51d828d4636378582755067582238b654722adb47246b6a8ac7b25429c1844100aa6d1d797216c820356c4540b35d5289c76d7443527bc4139d63b22957322350283426263522336416932ca156292ebc1a723317c4474b763128693645517343774d14198b2294e8352336274b65658563255889451727 (by decide) (by decide +kernel))
                  (checkedLeaf 671128640 256 0x13333444685a3b681291b55203330299a2118283bac0b0eb3d34815513aab83ed330767abba6212a1364559a4465367a235b21140251352120962426d3aa3652052562490442d3449f928260996264a71a886455b4444b39683d62342640865bcc8a73d612c62c6057560da9e136a308303ba6346b22664b503251bc54415835 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 673225792 256 0x337922a45ba894b4b56433239a63a6357332050665444250512ca4a417527324a1440b36964b117242360527684666105a0b03b44d613b56b6a9564955e6346536668467422319c67b1381b328a22e53eb6a6a7b734716974860863226511c14c84e237565705b13db75b7b0c91669410328f624333834992300668a33847af3 (by decide) (by decide +kernel))
                  (checkedLeaf 675322944 256 0x6668a239c9c702747339438421971762a324522450421f4c13d2269c37a3534c7a0b4465554788738832b3167802458301960a65939538632a504387c322406230553752656c4bb2b566200315395bd308373736313921654c4b441126876c47704517352c56546533647b7464b41313d040a603628732944026528c53a5c793 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 677420096 256 0xa464f83001c3728a788b013516353c0255392615a6736c71632673160e142940165d7581685b4024a384614c59c98e03351b6102633754062755664b3431c29643416a03b24449304e11703526349b432578639eb9cb058636560526877648647a55a4264847406454b332347717a7b1194803987588b2a32492643934736976 (by decide) (by decide +kernel))
                  (checkedLeaf 679517248 256 0x653453c24700684603945232358411372479394045467332367140773b49622357786d4c2e56459d304813063e6d2034616508b119c855232527b6875ce685a4526066b81c465968186b35a6ab33070822063332074b2d2580414710bb51b506a37a1655398b86d1368b562792398a58355185354738a31093b516705b96843d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 681614400 256 0x742c242635b5bb2385433434421c8f26194a95d4364291222d5a0b564a45617e70168660293d613892507b15223976573140038b5dc4246cc2747c67f7788144ad06367d246b85431ab40059549c932db03133b1154330560529635426a126540014b745033854447444585b067529d2b187584975928251d869c15544ba72e9 (by decide) (by decide +kernel))
                  (checkedLeaf 683711552 256 0x112724761374b8491d5a0454657c350399bcb5336c916743b6515ba2903b9140ad3703764e75047e13692a1c5538546823b1506692e91951984153547c243766957b39155261417477bd22cba7305511da64baa75324406752660537762503ca3301665a684a142706c6564256b551806868270b8a377d40ba1633585b603b15 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 685808704 256 0x4356707b0029215c189346bb549343165b62b25ad5b6b5261462135b2799f4d591317c44608355487437347372352961b338a3a437b7c6534840042a05159b21e463665052484177507c241043358a3d9226263317496413260451265184665a36be388b0a446596527606a802582305b3437b828231960779846b5331b97673 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 687905856 256 0x25594743c435b6204286603db828326b72974194930c4622354c758c7997935374913bdd82156a4127746e4a2263aa4365019841629513a84520a25356674b6122561660561b32bb425866453ab226b3516a460c42342324350735789747033a15315332b616660776566263912c65677946c3165539322756a18d277d285252 (by decide) (by decide +kernel))
                  (checkedLeaf 690003008 256 0x5c385483036544323125d5b2899283216114a195726252b61464fa4841744623938b754691e359630391654429ba6654593d275a4b70884b05e9497556939c32c1294202b23190da77985c162906d852a1174374730e32413016906217a39224464204664476485cb6c77972592320543431563b48735a1602647c5402787325 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 692100160 256 0x7244993569977b4cc466695485487455850284a5302668a0a719c86067a524331396a7273325b58578546255d35d63665337692392d63223d575508207560294766e32b5529a07343313358aa624b4663809372526147c5b23b87a3403735251e6b4d8c92c3537b7b1552bb679b13803362704b2a195a26537633869c23d633d (by decide) (by decide +kernel))
                  (checkedLeaf 694197312 256 0x5a862456345353892955587685f43502447d34c46c7a516b18554b75964c2539a563465547847459cb3898485b860954c535408a3015237528395a1bc37bda97b34db722f48432c170324c46884164494d023c2432757a8914557577ab915e88257135d77302a0344633c48cb61d5252093141848a5a95b7053b1959525e695d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 696294464 256 0x22165230423385dab29145191652786936bb43c8921114b075534345b2636339748148650cc253082b358b37c2f46455a44b633c4e1205854c5460447132664c25295e597b7d21021575b60a4653a1c97885b99806a661ff1228652d4b544145bb7a5202a96554b4539434a22e95aa9eb644145c3863398a3527292466773472 (by decide) (by decide +kernel))
                  (checkedLeaf 698391616 256 0x48ab54547b348421417954367a5578851bb93646614a8258365312542693a334a795335c31128247775574b436a088e5e8515335b7012811037b3795193915473854a185d893a7231d66a4b0747883606252609327295256192ae2c317255735b1b692b1c38269420362472128a869251625165b49577b3e39717a3761233097 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 700488768 256 0x2947a1506974a58874816461650141448563c42b36d432203e54446d642136348745536236c516087453d7026ca125674985b5663966812474283253b5585b60864535280a4a8059445335184b526a613272243173535541b276c328145813a926d42328b8323a453625223567403428004a55a01330707a814b550123274743 (by decide) (by decide +kernel))
                  (checkedLeaf 702585920 256 0x250643bd3795d14b048e1080045691294175632b69428631422b84dd2945b689501bb2322b61b33a4ca32616208739b517687815d4368355530347773d44862213b374835d133a4251335825671612243b10397145231689323421369462474922127823345840673e431756bc82429a72c0c956d45e24765475a5356b631624 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 704683072 256 0x17644912947ccda19a10b437854210440e123bb376038773829d56546533857661d52355462447b4b292c4243440594368d8a8645c37474db885b41513b39747543b9633483536c588336886637d16833316697785a4131ab38bc736032d811565451455162121a563795003063560a3586336562528aec9ca3314c64b5a8ab6 (by decide) (by decide +kernel))
                  (checkedLeaf 706780224 256 0x954442177ba4b86b1333070d2b3178371f523e8222b5b67887666387536827549a26508416811748395776423422874005624050936322624892b4c5015695d44a0b5012606d662d136585b68220435756466438421656732b601397629a1d50855041b076c73b8bb522c0435344c733433846c7461476476852aa68b8843146 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 708877376 256 0xb454c627458724722838a8874218b893125b81794e851cc3512151b35158526b4427867940387e97043a734b85c9253d6425058612457c3a75c076d4574140d14b732c78748296333d212b06e96b55531272146ac55a41a0744163b68834b6536355046b6a4cd220547285b23b335c94570566135211504d33044744b8064826 (by decide) (by decide +kernel))
                  (checkedLeaf 710974528 256 0x40435ad255698315013481b738b457884b46241d1943597b82489466c36438543834880a5354235019815c21963928a6074654430812883335892b1d8c6143545a3364d33a925c987275c249606b8483b56b9624502460d979ab10062aa2495455785aa00794773d243c34534d3b331ae7293a577c0276973cb06426676b53b7 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 713071680 256 0x5348d40736484500715522238a34a18a242757a313c023154851392113b934646652366af4672615860d6da35b0687849465521332285564a5d94c2818220a10c2574548524a604296815e2b22c249517528b253517030a83549c94154a5452223b38b1c397157c53a727393716984834742b9577614622a22957c4a2644b5d4 (by decide) (by decide +kernel))
                  (checkedLeaf 715168832 256 0x47596042226187b8c373326340676067830542b9894231917593036515295474d0a21b2846d4da4e57534985334b253365327636715b8e2380ab913d5672d961855279216116411186175311b174c0d58d72324588b40b694a8244215256c8343846fe5759681b50042203caaa1290b04d553c0797712a37190928314bc9435a (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 717265984 256 0x30156735a32132434339550a328645ab34791752059241a5d295c485855773834226615737662b7b436585243249013983514881c4886b5327946191d39bb3705332606b203cad16a47c24c502095db6d02625938c34355582381e33954c638664b3671868b655365c15633701a35a26b9b5ab7754306942ac9383076194bc5e (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 719363136 256 0x326943d55c206375490437c86182b501d444d529a091894c6161454075e6672432232760506c5d984375a85657e75025d6950d732a1455378a4767b205625717d5826526673d4a64a19b504a06041d882a0b06257408b6457099646462aa27176907123ad3b7097622b94a33676325719472344b0b52944ca18957005c64567a (by decide) (by decide +kernel))
                  (checkedLeaf 721460288 256 0x756a0202c86d39c716b944c52b747465466959108e071653163be522e0533335469b35d78a25111517a3355350403451093975826183033375242a3474970257c4253ba9306906583103aa6c6734662657b2416441051429c77701d47231077593268862a4065244b78707303d551ac833756441636b29535962c47281272341 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 723557440 256 0x4438b37547470268697b54055b64253b49b5215643084722c1441c88783542395638b3db122c454594328056023776a58a2e265a1827552399a94064c527213a792b15397612110958b522b4645747c638a5962660775c6c560574644b770153b43422611739b45855c56132895572a56bc4714888d02587d340558522789633 (by decide) (by decide +kernel))
                  (checkedLeaf 725654592 256 0x73760a59b22a2e35415436815884445401b0e22390808b38037631135a1503a9837875363c3465504c55c64173e76143894c8975277295207384cc186628a073679a13e73f73362558475a14843537533092b53646435b1234255d64b7b45e6943da2d6514575c5557755825524343763223535c3b4945248795c7850064235c (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 727751744 256 0x64a860077743369404136c42524ae556336597373864835ba63a74af3009424733431173e8558c340979d895194b9b6194732c636b4738297917467ee78bdc71804a9d46520732646014d659364a3186882652781402046b7718505c2373770b1b7145983455988030331a53522768386778255947d90a7d280444d25d820873 (by decide) (by decide +kernel))
                  (checkedLeaf 729848896 256 0x0d3205247433318b95b5b4524441547b451250187663343466e38152342e2973416ca3a3d165023b46c2857d42493704279572a54165b425731c351c7a7217b73aabdd7875743656b663310415a42316843a2bd89c596c2382baa35da347635c5b13d4931316558478854022668631555027655581887034553630675700d067 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 731946048 256 0x345664435429a277717749170638456626c6904c44144665147a56ed83a322a16bb5037914eb6094158b6857a35bb03b4705421383d756774313818bbe0a45a2223134954334d87079827c7350d5857413319a81c639399683437568464920d5d76b870d66f1401c5935d47315a7718a18794454356743395413117b85806728 (by decide) (by decide +kernel))
                  (checkedLeaf 734043200 256 0x6728474246537806a0323177a643a628552d5827c8b31631aa654732287233790ce1468455a65d4c79a68284b04364383d51352369c2555138a4636bbb418786eb220632250925665474588e04268312469063c37b6222d4418164326434476962372941753686035383a16340502840255c6c89c522a1db0333d88c7a725080 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 736140352 256 0x844448623c65a092c87a53877563923b0217554354447d46a9732b43c4cab55944439454ab51285ea5962537a37a52a551483a32326811d535066441988842595715005724280af60315058474726527d47d846085a4296845568360076b7926624c354a154780d6cb314618525c52c1c64722676d20534d822253784a155c36 (by decide) (by decide +kernel))
                  (checkedLeaf 738237504 256 0x66461d233902423660287515376107253864379a30854880b7ab44ba510113678657706747346b564205957327234130615627a21750149721584545026b54aa808497b5bb466723757026038b22d64e53664e670794842327b263651364cb15445e54ce0368153ad6b214a8694a46d7a9908b4213e0609d2704cb8384bdb668 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 740334656 256 0x5568a4437763d39463785621c33444a358c063d492c1072728d579d2e42021144de15514514922221185d4455374042616a0523402220002361145a319947428886263b485555b4072552036743d42a043165361ec155832eb44633a35e232c521ea4b45cb19a63167150258b1382363d73626021147662e698314d898655b49 (by decide) (by decide +kernel))
                  (checkedLeaf 742431808 256 0x145444ba6184566489217d77224a3712ad6c87b37ac8306457543d614e6535c043425166566e3cd6227417ac6143b2050743559257457528525224282474599830441d7347246c0e13ba142766c370bc153752535834809507934a3c1b696484495b60047579022b430c596556a245532c75a194192497201443600695757648 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 744528960 256 0xb3135adb254032897570696c541b3052c69b35357c685db7315947558597282254218845b38b54774406854a721636d48459282443e1829116aa865e9346762454554607c6744c43b6a68b356317743227828125730536b7522455377b8d26ad6322921195b9703664739504d9945b5a7647035642a31a54568d92304b771065 (by decide) (by decide +kernel))
                  (checkedLeaf 746626112 256 0x682152448323862477454032764153367154c34942624e857bab244b358826987923b8476158997134b4a23714849168401557331140260422256649355954872db4a84136442161b254b63b546ab3a171b94516331544533a794785553217b8575c29338130c797331322596458a895746426265b84356a9562642b847a5981 (by decide) (by decide +kernel)))))))))
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 748723264 256 0x28546495a34191593472962b326012b02354043235ddf74444a8a466c8665685b302e7044757474645d99381911943d3c11d03467c726942935b8426663935b625b89b6485c473014043602964166456548434b76106783a57a633465c97b0765b2b89a96966a1644b405627c744cc265925b8473aa021966703b351c44987e5 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 750820416 256 0x41857b653477634577172c332c941d91233a72ac9723445c67303253548b05288728944367a34519c4426b25b52512d657b096b924354347532d348e57b829b10ed530d3667b474647ccca5348d9858294140583656b18506bc90570863e7893346d28a1b86698c766311c19b63761688211b2a0672a8b9fa4599305bb4a012c (by decide) (by decide +kernel))
                  (checkedLeaf 752917568 256 0xa6e210714b85254d8be2502c1c7d24da16b445794567717387196546b81c3b5cc7536437215673471b85374393ab5497580715c94b4d65274603c6616255807354b425b41165b623044c258b8c64189aa72ad555286196233b86a73423629744644a3dda5151a497b0478663875807158ab7876a4345bb67d446d439b278b8d5 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 755014720 256 0x83996c22004189427721250a636aa28c28b5a35647723d56655065a55121a0472677446c60a669b644240cd420478324427625430538cd404059c7513582a362937432515493264830c9209ac7331c354132c98b414da678bc4c64567986b145572c7c64d24574b85222d7214886d32433943514525b41a2129575c882737566 (by decide) (by decide +kernel))
                  (checkedLeaf 757111872 256 0xb78874cb3343987647d9b2d799580695871466016a283256071818249bb328409122473658d05840602624ac2433233746c419db35d32146653573b231245127c53863645722275a4591538765a4c01336b81407125a6360b577550b29479285b28b4856772663853a5154263bc4a3b01c617ca53b76e86500152b7b432143ca (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 759209024 256 0x51b25376647e849817c55d21531465537554d03d1192b3aebf2192b427825b90965267913a234145c1057e731356b05d84396713303006a9d7556a04d026215400227516c5922c51b54685c36428687462cc13b1b51774b39a8666b581525a13658544633c733d789b5c69556363486ecd8b7523776868b6623238343e703515 (by decide) (by decide +kernel))
                  (checkedLeaf 761306176 256 0xc8d2672862669037841529897312408652372858b32b8863b7273e606657a4d80e827d450593b47503103446d54b26b6b6a7ba80a95320508d47104494a7355bc5319c7b3e5570c0b1411493a24168c69789b62797b4a6327b62d69badb85aa932468484943738b78b59158aba261ada78762309089027472481860850546820 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 763403328 256 0xb6ba5b6568a25687473b77845283648535233b210582609a79997535778448bac3620848c455a764285829518396c34593947057221297521804e03065202371ec5876c040803b432406f62b44613421796431b0b15526d92c8504514433b2825433050535344546462543484042470d7317a264246c178560352b5ac2cb3064 (by decide) (by decide +kernel))
                  (checkedLeaf 765500480 256 0x163044298b2210d01838534a5393a65a3604774e9678247d55865467033e46520314028449703050390943466a1e4535332d443544d310273751503825c4c441b47620236947533432448489228637b47848706430a97ab16a5334b336238a6605a07bc5423638525444eadb55855a5d52521643b4595d70bbd364c098335a75 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 767597632 256 0x4646862874e4883a71289464dac2857282a234a91692ab0554423731e463a23436878957508288423734465872781484640761455510345334058d8ac6700625bb37a350a0d0310b218064570a39467633064c8a7da1103525910316913b0390608661203625b55d32914387484c7c42443827338899360024924a3506516207 (by decide) (by decide +kernel))
                  (checkedLeaf 769694784 256 0x3ade85a9d421a86216455446a428317447602647a8426c14056b112dc47636576811711055929c49753315023666746705c2692147d5a9051cde76662673b6244777845766534101866675316574266b7bd8d4783614244202d5728764232b6405a7413674897863730b86b5148a38534513d22324805eb675842736018a2d67 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 771791936 256 0x4647d767b8363249e11045862c64c19a844c3546b9109b37d4d5b12b93b5472b55463460165586651b238b7660d99752b363347a3423047e2285c1834390c6352332463573259572a39259421c57a662c982857553e4b67171347236b48d6b457b5776a6253a49b193d9a39840e24322b818288442b31533302065428d33a275 (by decide) (by decide +kernel))
                  (checkedLeaf 773889088 256 0x553ea73794514513a15c92c54557354aa797674b2b35649677322226b87c65725455762442b9ab883805256624b4593d773be476938548135b94742272402372765a73661e4141315379166363b7b246058b0d396c441e37b7844ec57770741849354148368665b2a68047a974b8b56746216835032367621386a85536673856 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 775986240 256 0x35d20330828644398d3465945023609587774613436e9375d10fa74381720733176052be42c1d4052760571a8722296363735592323313543666434e68434681648344323cb26138486d405e2391b023d06182202200924bc445dd73d2178573140743829b955851d53324874903c73c3034844542a946d467b0884037494557 (by decide) (by decide +kernel))
                  (checkedLeaf 778083392 256 0xd13434c7b194dd37767602ccc086024590ab4b85de996a3423948321335b0b42144d434c6336c412b2a96999b235a61c346669c353495a58b23d64352968555535a073923580439754374712140d877323a4766c83931387998350376256ee37066872d967d51801411442778823d4bab73274572b2ad84c007382246673b055 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 780180544 256 0xc28030a609348253555e503397b51387583351a98873200732062b91885669e629463342332bcb526662116414b788a3216098130736563651423a1a60749b96c2b441a1d1554519198a2957492c311349aac128463648353740389766604492138b6954961bdebd5b16a133131b51a00327c43b0385644a412aa370067444b4 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 782277696 256 0x6734367230605a5a65ee1a998366444dc775787bb7e55772642474a2c4da8716299080da2883311454d3706c202491745535a84b338640458307450a2ca72062507571b373e6643d447b17a188b1586034ca84585994301bbb0b4577268476a927397b4935096623c30a793248735337648b5709c5b8b17a16807842e3073751 (by decide) (by decide +kernel))
                  (checkedLeaf 784374848 256 0x3a5059335b5d846a246b7d575398524737aa3247313a23807a78445508a65ab3a676864991659753404d2d43ca9d23a7843fa1536a708a5995372d9298b4603b8d8a26634bc656ae062da8823754206644c62907014579023ab431111526b34523684085834557b304771d4243633a4ab8b23168233b2b8c0504532387a27172 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 786472000 256 0x137618655550494475b245432c1397628553053606367a23a2708a24d4736a07093b5dc5eb14c9824111b22b670103559a3074463a2b34ac376b161048293128258c25d01b477197278a772197850d23066263d84421542346372893700383415315c777450335779431523c689b271776832630478323b37132343340636b74 (by decide) (by decide +kernel))
                  (checkedLeaf 788569152 256 0x72673d765a45a688039454166213354c454527b3243714336480438655544803322cd15343c568b8642102365574366354157b14997dcc8497654a6748cb0c832353a22b6993778a6557778980013a822a3631a824b3555d0b3a884d153443044265a555150c749a70375947548b218455264b447a1424daa371e4e34066b8a7 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 790666304 256 0x7209855881b5565244488c94436a41216177a45eb9844228a551e39a92eb706b11aab665648464517ac4884a26a2b583531d64c3537362846e2a4184c249329280663a1076343722a618432a1955384736336903886531d844b367662a550c930a8305e2789685028d545707280c665f9b01036548b2231309e3a236e3693340 (by decide) (by decide +kernel))
                  (checkedLeaf 792763456 256 0x458549472623b9c43b1958b705377bda31531504557a25323486646180465a7112d24324dc876235406b72241b42a654688231b448b075793303c3552654ca2507d14538a6a58248931276646231a196a44731787768a7635ba8d175147614561526444a254585735b5036994b0039976651007b347577244718664a33356318 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 794860608 256 0x80a4b06a2a5cab3577bb74c5358844bc45b587ca737661d94084c52c43152baca3227a456798c5735bd496c87375a3d92606a9d2277433946765521453496137968bba1084216051074693965ad5fa9371b36e06ac5ba125e07b21a53a6319ab20b133334343166933d93cd852329d6345044e9456b1b579376326474255e34a (by decide) (by decide +kernel))
                  (checkedLeaf 796957760 256 0x95054c755583162e00351705b661b2245cd502928c23644835766437c34c3538970367797043284642234c494d7063353683584457b2314372904c82b4036369273bbc9db47e023963262523a374119727219983404c52a974034496835972464a89b88a8164794a2045663114d73d6334214588243524b4429f0784d5333812 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 799054912 256 0x0593981b172546054a6921d56252366421552548036b782a7a7e35576528a66e47b3023c3c63491945340569404714070665657423aa6d0b1463562a4037415463655b6432838075a14571b5b21b1250a1c00ab9084422528e164936b4b61a65bd986b362842253b220727998db4725cb6983852581672e16716976150279b43 (by decide) (by decide +kernel))
                  (checkedLeaf 801152064 256 0x63057325da8146944845b008444c3601465487b43313558534d6b41a4b339b704a91d444b4326649954239820524683411d2194976c42acb73d2374a016eb128a97a4b9476434b8504836965651936c46973875c56584b49e149b0053a885147b23687b00626221673ada553e9442cb54424b24352c93620a71c1013285337d4 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 803249216 256 0x871b26036bf1b1460032b10102735665225625324421597641504b0327cd26b07055d580c530349317346337799b139265234d1432364610444268956c3805a2c221c35bd7136b9039ad3b4b31315129ba44555b175dc568b2b561253547370254a42461931461566582bb22493735953ba5b1b7a5e283728831901bb4313141 (by decide) (by decide +kernel))
                  (checkedLeaf 805346368 256 0x53b8a5b2b671216394697a888c810424a67335c336c3c214c46653551317855937225698175b193d22b2b77982a5d312877592624410356946a53456122d3d16b09c5227626954d52984a7412a54499033736b873243572936724760a84265363328224a0205b458d785620942b16419774213275e2487155775b8b493249244 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 807443520 256 0x26471664a42338c32d94a99c5b69594000cd4726383b6231715a46076435c32218dd3123375376a34329acc407442e584340434a142d4e0a4b6b3bbd68837542b7547a90b57272c624d632645b26a57ba931308777587597bc1273786389963591404967249365161a82730678266b509844f475372b289a7aa33a1756247646 (by decide) (by decide +kernel))
                  (checkedLeaf 809540672 256 0x273256d45993253713727d974941aa44775187358580c9e1345d6a02b33525636948e87842b084c262a3a3883006381c524c5387341b72d467445c45d594523418c5603f63e373b4b64923656d62f226183172a357b45a55b8476e72b35287278be630322245701622078680677471425481448d23b385a5633440a291297675 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 811637824 256 0x3800431618bb4651444886855058040a256c02369874624b488071725b6315aaa4421b31185413237709b82246b71147007a504132a8443224488c43567a122116635a8a135e53255b343309a3d37225337b54323a1649533132654427031370b3a92268183706c365b644c074344977b2ed5560b21ca5da0b4826c526044746 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 813734976 256 0x5aa381850c14b1642b432d3b536584474a055a0c082a3818a064a3701655b3149355204bb19689675a30c249475566632b5a23810131821280657255c916a3408d9d8b327297772d67b18de3d5516622587211a7a687528d583c991531261749035b51b155e570563b8c54337a23b1623259015333bbb7b7659c18413636450b (by decide) (by decide +kernel))
                  (checkedLeaf 815832128 256 0xc03471555ce134177692201abb49b51e42672284543821d549b3426608a28c713784674250aab722675862822643b55572a57277c6a10978a2a6b42d2570bb42290b12394026b43072976539614c5ac25188644fb7414a659a6382b44b6116d9153856663160ba30283253382b1537475538bb1e561346c73363316411597351 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 817929280 256 0x61ecc72169e0047597465074754124356790933b2674317833132239575054046b497d545263a54264348060d77b444700483726a8174b4b1577c18b7358022adb5d6190226543462b458c4985b271621735069c7c97c9248b347527622572523c285aa5157228a06b2548554401684b026530b6663746641320606302499752 (by decide) (by decide +kernel))
                  (checkedLeaf 820026432 256 0x84555592862046b385d02df8393a50d5375c72b8233745036d496a3604440383245b132512b58325c28a3474dc231c835514782544b9697901b2090c27364753c7407653851b73923d71a9524734b7a843963419522d66b3b0682d8429223986c233bd174e2a14c87478334282a64558a4334547329e298771a1b20259497164 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 822123584 256 0xb438a6922318b324753834840441e0867d52574b32101013c54747b140232b44b732230b184054774324b829427758211735361a9418781c6cb62bbc2a91631433887154828744c67b0633564851674116957024a9b465141745b676b87824629d83a34764068845426b937384937525ad5253756b3450643509536199636384 (by decide) (by decide +kernel))
                  (checkedLeaf 824220736 256 0x8a68385891c693017593c6a1545838bb83a51101ba2356633bb307316cfb5275a48064401875982745253996a72530116da3344192501044842863b32230524220518773a563e376522b33156319056164356402473666954633138919044744b77065e46367664681774561045930176b343b3b784860626d2365d6571a7455 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 826317888 256 0xf944a63b23e868167d31d47ae47715b63b6147875846430a14913384b467468265b5bbc488934a450625b38421a481304260647444b5fa421694214531b56607454137349ed4644b25043d53a6a287c5567a6a287760372a654300833675641a76e76554552b85640250da49115564c88d8330bc611a74fb8a508162d56706b3 (by decide) (by decide +kernel))
                  (checkedLeaf 828415040 256 0x038939154552c4346414423b6628e425273b1831595c14233224905422056739b6026d750657256795657472d446a75356a2260b403b81313469a436c25ab84c907084666138baad161867881448695926027a74279578b891c49679723335898961283ba23a451b27342686b72b6134022334504543103347765529d6474584 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 830512192 256 0x162375428b33672547484b52a947c5432928482375331038764fb1dd35b74ab9e63862644464c1017188554693232725cc54453924a54b333418505882841295b7435ab4794435c364b26169b59207b6a844b37972774ad26ca48c77a328a2a3625ad83274b6432743641bdb37335103664c9647853665b85a64590b28229341 (by decide) (by decide +kernel))
                  (checkedLeaf 832609344 256 0xb559115703803413776cd5c15743b8137169a3573a6654125051e376b8812417582656c86304690730177d574242263b98958b08827d87aab5b3d40564151732108295905b53b5143c1616a3955525a940677516675244825353966503bb7d95445217c68a4675506d6940bb297b836737465d6782659c53a147b44364648166 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 834706496 256 0x87c586603c169269302266280150792226d8015a651587b6b31050934323b6d8b554390a376942351362e68378027d6b14d5748a5823b493303f416330377543412ac24376b655524652825244555537b30746358d53b6638414ed4762041970187373a2c5c5693424bd2177d72665bb32beac5359b6a244c34c4a3083360827 (by decide) (by decide +kernel))
                  (checkedLeaf 836803648 256 0x07d57864b644241939325962384154243602b426a4d33ca12a9372a6688235a371645580a574d4532853966b676353420a218117399236537439215266314434614433569478b6882411a1b5a155c36a3e6568576d975246211eb727636484727a805b7239b661266b04736ed578a7315b94c55d7f3225c53b82e50733452772 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 838900800 256 0x223939be3304bb5cb6586171b2414f4bbd6664a4e95bba4a312854cd348302b8e8d59c7416d73720036548c98b33454a9592e99345d561ba044538546843a7b552e41550a68453b61626855ace254037211461b8279432636b42733da2335c62675b13372b4356199164368c31b934312332149478d6064294094b55734114a8 (by decide) (by decide +kernel))
                  (checkedLeaf 840997952 256 0xc741b76b546414483b86c092d2ba42355746b03585585244897435444626a65652b29c8364a3632262c94a1202c6391766c712ed855064429c18da59043b553763735876138090482c2589c42b697637325054316479773360834113b556722a496934a66536a9343442b519bc0d067568a038b06c446079812249396b736294 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 843095104 256 0x6563926d31583145959210942521b3145894951c476a52e5364b0d443544a4c6b2862345844624447219ddb9856185608523d44a37669251753485423502102546c54376e027916a8450262874a423f07b59b50861922b6246c4347743846427224505a4964732667658604e89d567833426677029358a5d414d332439644695 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 845192256 256 0x2027844d242364725574633654601828444250313e45912d0291485d40654a5629c563a757232149572172cc6431318a97b3294b952326983dc8674676751068367d54c469448462156095769d3715569709623ba1b4c5407454b2520b443a55313bab24b07b3448883dc625840882bb8356397312582b49a3d64304b77bb993 (by decide) (by decide +kernel))
                  (checkedLeaf 847289408 256 0xb320b6222771b85462622c39017653534e074676a72557a560423509428c15274956345368bb33890062a7668621294c195874b5509044837326cb4a1764562d891597125538067553264b355954527a67084b3662e54163a2624471763588434650005376322a5927c434366727493708c257b6463b24b13363633642ec1746 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 849386560 256 0x373062039253064568356528681854267d635746e4425603e821b573d101428766b40538b737272776187a213742719d2437124b1017c16413454525506797902a4833203878bb1577304e575655c25d43175e34c7533157628524a3b8cb14848b81132a35586457c6538936b862390533a27e521a65655126363657767a2733 (by decide) (by decide +kernel))
                  (checkedLeaf 851483712 256 0x829c0b047335844337405354546494914355a104528c003b1533647832681caa850eb2a5333614461924163296303654266b78436286b80339243d9747778b363b362be5570683b25592a4182393a855624011b2423245516642a2b6285024c88843aaa5b158067664b4056554932473212a757384b7b5c1955142610203d3a4 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 853580864 256 0x9e957ae86435504190a50b874083c18485e8b5513338326656db39593c12623b562c37340541d934e3d244959060b279175670b684236778765123b624652a64332b459775874446a761b9a21380c7434666e3b3726b61d18022561b40b15a7863645471554137281256557b435661776be92b78d85382322d234516165119f9 (by decide) (by decide +kernel))
                  (checkedLeaf 855678016 256 0x1520dd105390904426695b31a62cd79232083e4503748b8684414a81656193988b8633866423616a65075082b9826a44b67768b0c49d058c9c5b09155356b04c607d7e0491c331b536221c7723128a3b924d343568237a6b767c1005985238518636ec423475340a42855367953228c51d564952942941394683d60c4a5d92b6 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 857775168 256 0x541d53c6ba41462aa51160364b39a4761b54b5936631422d43353305092554484545243773e1d530160554323377d1053675381c9021476e36632a230397075b301349b956688322dbc4931361961772e5283588764a0836151532693214c42843c629549456782b54b6b0d969b31c64365e00768341825d64e3543c31b36256 (by decide) (by decide +kernel))
                  (checkedLeaf 859872320 256 0x120764a314a0987cd49ce96b2266585b72671ab066333259a20241a454560214232374a4c368b5d6403b655c5845498237024443753638ac007942369559c8d236338b21c3a46493356434d80e58391454b335566b516b058aa26242253a13895b9442b5767b68812269146746738720637667dc536b7b536646633767c2c254 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 861969472 256 0x55832a4a6524052aca810324279e53a5014ab5223647a634720542a9883ae3462526647552778699223b3984302b0b7a4476721146393a13aa34864534656864b08c58a435eb5c9532bc444b0b8e5420b846568be8552b357034c4a6742aa12d93285046a6943257a7218b6b2046b7e418470134c35b46b44638748bc095012b (by decide) (by decide +kernel))
                  (checkedLeaf 864066624 256 0x75983727d2149486053678b79343c574250035947160425434392321d284784a602210ac44b330496444c356632153632169531938455bc556343b766054c448534c45a76590bb563655238b0b50577142958244052874ca50e228074c3e58216414da45c70564066b272467137a3331160727583374a8c308320816298b326a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 866163776 256 0x3411775b71526190593988940b6b633542db44a6b913595b44b343315b533355683868082bd4b4599335425b7655a7981478b61536474863889025d29054502354776060532a34c33c16c17944741665031318226164334479888e01935a518b522473527547b9352452444156445165e89462337b87054987b4b4255356076a (by decide) (by decide +kernel))
                  (checkedLeaf 868260928 256 0x5c59c3c053aa54d60a0327b2512584a285755169838749c25122338665400754d513a5b124663be02462489931a86b90795735512072b60745030d3c61333343799e61d4451032b4504753a4be505c66523568543851a4786236866202774722142350634544272b0149ac7797466716b50c5474d55840c85014216894473846 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 870358080 256 0x62453b9115c4d637c53499c6343151222c5d69167435e0767ea784268717558464673023c4403b2c0957b67d5303669e390b9c377425735277ea2e353699218575114130306337b716332512b8c09a47432976518c1451269357548c397667b52a746945dc20b395612136b87b37b565450375916854a834019e16b54649340b (by decide) (by decide +kernel))
                  (checkedLeaf 872455232 256 0x5a236133b7932632966d335c767b9388a4d31e8777a7582149a52e3946c4150520bb55295726520b71634cd658b417be3c9a3548344271a00388e575754141c8c8063195b56459942765916d11b44353188753184315447a61550395103952a55e37402705303646196618825960bb41816765536b356336422a06885b162536 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 874552384 256 0x7388b63b540604153325a7615526059336643567533346644d6579234563cd43482b56d158483301a384652599352286520553532350d62293919294b73e34213a63289226544253295275922657520843436223864825365b60b255657448b7b131b3e15b3e594b4512a76b3414567cb656109d1633323d87656522a68871b1 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 876649536 256 0x783a07753aa45a482755146062235335653124d5544bd082a74b88a5552511b4482d33dc395b476942ca0a4c4425999d1259b445485a040b270629322165123046442524223757794119445a71b60633e01bd134d5b471d016532226215854d34964865396053a6549db681910d45099557c4245337370aa33926477b1a66734 (by decide) (by decide +kernel))
                  (checkedLeaf 878746688 256 0x96474221832bcd438b593b43f15a056346652444764a49317542c44b52417a0ac034383233865c6583643a943136b57b094b23a3611a314c40b457723939333917185344768a3062316b3e4361252703099c57544d78427406572182b230ca343178361439556775430256628569648488511a983995267735483bd333892a1e (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 880843840 256 0x3e4909842643336e42509449404921b058347677225530365216558880533264d224655d45bb9341270184b17535c25140c79455c9b6093058a475133d078254731b76b6ca8aa32776c764152d56775d76a4e5452c2313286626745665c45d42412327546066624ad36691738ca5431648177929a1005549e27215862a1a9307 (by decide) (by decide +kernel))
                  (checkedLeaf 882940992 256 0x43b2b014581e65a40245a3965222997b142a11035496133102c2990660a92e55347037caa465004538578c7824b635370b5794bb5cbab3865064da4434b594da75123422c3835d46465170658a6867a750b24979da22bc088354674d592d4439819665662747a0a46635573673132833867b6563b275222317241361d1470488 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 885038144 256 0xb3858a41448400607b87440936ca66875964a9394e48030a647606066a286446748817b785370032674714169935c6921a443651a8764585b75bbb23275b88772a62b1393ba6c445a55637c52645e463516b2656e18941482b6a64661a46b218268378727927922976327415b44477091db8d35b63604476114034817a061a59 (by decide) (by decide +kernel))
                  (checkedLeaf 887135296 256 0x2643430c2a2701b8354209462c3452b2a59ac9730560617e16721b3381b4742837648d13c6836177772d913442d7b2952dbceb46a78c363082400ad09711229222a52857b6611b775456435a45d71d53282242a5b25ac6c47259404b6510854b3c0023893345738522054c2042a5344516bab55d8a0c73ae34c2753ac9308224 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 889232448 256 0x1400b93951ac50a7865201272261a1a44713b45410291334379412b3c6639c73b81a7153275498b44d1a75dad24956656637b033b86333347258b2755a30d7a13d2956287224001a55647983c552533806079b2654709e577a3662674675576bbd65415284216493646e758380627d722447531440366566d345c77775d36899 (by decide) (by decide +kernel))
                  (checkedLeaf 891329600 256 0x7225327bf34624ba36237265b212446227d69096a855994933a5b623879797d48060257b4b28042e4b165538661467258c822f7d52be3546d4046625935156652d5ac79374804029b3ba749852449a05764921954033516a32bc945b458b752321443252541b8258986044a738ba65268bb4343d943040544a726cba49634446 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 893426752 256 0x39810059a91b40a007d384b48456b153369445370674344a3324b90446879074522226bb868c7991523e1aa5a597243315831cb397d1037ac6760469ac42458959a8904912b227304a39692aa615354545633795182f453645b034b545a3bba37246a6480b5528b23765a715649504149607429303723825a94715606a123a24 (by decide) (by decide +kernel))
                  (checkedLeaf 895523904 256 0x5a4124d206b8bd0595e0121508612062725143a5ccd537c15580bb5113879350ae4b66244466b65e830d1a6516d5635783287875b34de703b3830ca1173753531b54794039356853b6e73862402048a476567474812c8980232838cb3181d1b8065415d0644633067ad92733129c4727303845553a6393487557293160697683 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 897621056 256 0x88363989845559b54225a195b27b20692583318b55bd66a24011505441537266042b3656879d20753bcb6841144426eb9a4792373a550265a45a7529486ac78735658be523101221a2e40dc0386b29c5479156451d5929327b454932cb37c64a7565344236044883d6532e54250947abbaabc604435234c535123261f8938754 (by decide) (by decide +kernel))
                  (checkedLeaf 899718208 256 0x26a2d6d7615a4adb233547cb53647b3034605c204d4634780b17537296e797bb463885467759b413525e14b671741b32456552d449572154a49f4066501ba16052a3797232d95d2b1110354436877e57c53c703d2827b20b3ca2475671177112510b010352638253a12620355413535d498a4649336332aade0664584715b0b7 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 901815360 256 0x59332b586542ab655b411612110980bba775d5260363308994676a7b093a56683717065529646ae035c952245076bab73c61443da4662c3654b82ab786484733a142328251a14563074212764462284762f7782574ac45493983a0653998347007d2c3953445427b74592260111b35162597541439332310553585d956834b38 (by decide) (by decide +kernel))
                  (checkedLeaf 903912512 256 0x3a31514498085367a3435736245d70222dd3b6351667c83035b2c54546233062194b9a69926930625364ac2a55258c505d740c4185242434671341c16a2458334920517048252524d307b8978647885626769617b9d4d617b38b7154b4856169248c343b432b3c86a4502391775703726d433231b566513555c35664f2c96695 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 906009664 256 0x154916380979b965be15a168d2938286ab2477b417a718599448b6dbcd3ba226225b333a06847842045543392322ed0a3921323a7ab4c24386458571e9b42d4d13c3a2485577541303b4322a129155706d4db7e28bb41a268935397920b023588845d26b366666507d433121883813b54b3259a7414c39307a90628865442608 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 908106816 256 0x03948347237753b5ba0342665d16058335d2674883b785696055a3a4c9366ba75600827c694021845316035101626683645064c711ab9156b220457135869658324666b91a126512b4c7c648242ab24b3622a065589463a776552b38573b928213954673b2b19a90638a1842844b8073031318075631311263865a22b83439a3 (by decide) (by decide +kernel))
                  (checkedLeaf 910203968 256 0x489155265ff0054c34a50a791610491236a53675053b75b0671700457366516453f4866565775674270c84228805e7d563723b518535421961050e6304163a34b5e365a244850a45691866eb62d0662771bd3a2291742b543354442d543323a33b44b9159484ea1cbc44b4410554ba083670187259a6223412a376b25e467e67 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 912301120 256 0x384583732440bf34b453c242271c1755251c43756dc739a773232b33405ed08367c34662287bcb23415331c21b9c26740866242d54c55a88409515497215266705312b2ad016686565946448b36d8467366302b680d726396a54414724bd55a5b3523d008245550b4433754267806aa02944666ba993552d535303977302a428 (by decide) (by decide +kernel))
                  (checkedLeaf 914398272 256 0x6247649442bc64a66448434483b79014047515b2e18b55531661e142962846605065c396603844a36950269d2366c920138173395162ca284037a0518173ca22785442073941257467563705540434072a1839476254c2ab4b43423e82c223221c0bb506747e4823452b5b12861135212462415b31823689753335031b542373 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 916495424 256 0x437882bb1685898792724528424de563431761289433d73742b97c3b3d17b7411375054bc3811be871623416ba7c408544ba2660549439705802734053187637506839441a6b4412152a23594264b193873388a82321bd381c862b47a75226517c21464c33267b6356306080d2b27524933c6ca271292f5c516b6c6453445515 (by decide) (by decide +kernel))
                  (checkedLeaf 918592576 256 0x835875119b413272325d1736403346dc75da488712b44662153675e3325c542745941236839d61534251d2693b37662573584254246851392061545c77357945257c9be58510e03578505203a35334a79c650921b46cbeaa2b32165d546e31224326d29c1029ba536350650557768a6862c766350ca60c53047449683943667c (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 920689728 256 0x51257367574552874786694d7564727328ba3523c992546242034159bb262150530560676214b42847504a366026586472a56340453b61365d513a44b6595720665b352153a445b67e8667653cd571390971701632742302944635b77cb38854538265984421066467c534bb52a2ce42d59055848639b8a0396261723787288b (by decide) (by decide +kernel))
                  (checkedLeaf 922786880 256 0x05884b23e24d839727282a85684835ab44510984b413153625420bd32594637379376327777462b8e2ba72450b3214b54654e80659a235d53439563046751b635a1541ca632e30b775673d14673456068505b546b2430615066240451a80b6355e6476225c8666ec236726806c074a3932549635d163555543722202384732d6 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 924884032 256 0x33266242db04750a64380e7443310b89e43924b42705da611147255180644c7c346936833655605617c7a44246819c5955647741511212640502757929546414953652716257144b0734640247569624b2b60c82b1858a9685254544655a8223a55334e83346558b856135446b5233442492147155d54556691b803544f693a7 (by decide) (by decide +kernel))
                  (checkedLeaf 926981184 256 0x536b56340c54c8b5879589cd191c7e3b162404202796b5a636dd84715556685b332564760c14d6789424826a262d44343bd4415445b6e54567b24a10af76753d3356a45a245c517640643e176cd94de058623889b9b3543620540537a43c8746342b835e6534a6443054075a854d954119186c42a54295a86305154b555a3246 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 929078336 256 0x567471512876cc54264c593421462733000b70546855339642e7677105a392383a3b406455225d6bcb287072d234b14a497248450763c4752aa4284546076c233d648637c8501b3c7447168550b5374b2a0131949239247a5156689418036b194b5cbe6351592950636404675339226951028b80a25834a74a2b2732b7974449 (by decide) (by decide +kernel))
                  (checkedLeaf 931175488 256 0x67524b640412996795b868029036222430125cde39c502867db47427c04b213d34b768bcb7735b149658a046cb0452a3a55452473207682665d63b6735b44721ab7568c34558c74983b520214a53406045542980432c78b42d72679447566010433325785638115515497156b4786326a1172628d1d3976655aa57667774b5ca (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 933272640 256 0x217103a8564e863a742283500644143b1153d3a843144324215d429daed5232b08277546d443761ab3385447433567abd491845d62366a3466869641959023b03774337c13043b71b3c7b7629974743144004d55447713b63ec43441b5558457372452ca63ba69b771266367756764384a88e1825287558241421b7444a82812 (by decide) (by decide +kernel))
                  (checkedLeaf 935369792 256 0x5165656986694a10b6864da253610453e4a766604961062a340a155fda65415bcc1385c4b821a4e187a20413e8ab32a51b5321c71390130476671d570a64413864b555b0b811173795b633806449d328930da3c1bb2363335a5682745c226419631110733569aa343019389518a87269d21555aa602470264477d05329328c69 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 937466944 256 0x7706e6817404564ecb3550664b60a021d23b25c007b2878b55413b73575216480248c493145435bb4c3835b6724441b59dc45921b03a44873355d36348c455901753758356868d720833a9b534525626853ba832455c7496648436c3229d7a8a1211865d565497413ba43880c384b8a2a25831c2d1436a43b44338678556a35e (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 939564096 256 0x494517a58c555b625483b9c29579580db5179ca4451a37b163144272eb125697203ba5663401dc71522361545032657720672aa5c84381371674b43c43462604209703a62b2457037717a735231d74a133963354255aaac4266a95111675b6252e835046003400256a4d5224786b87c3051734ba18d4a3680830759342214260 (by decide) (by decide +kernel))
                  (checkedLeaf 941661248 256 0xa3310b54d4836b5565023367dac57576704e424bb03da4895266323b53892a618b38a067c37345b0534ba1074eb9713286170226345551e46443b23570764b66699572c315642451453344135391e4280687386533141389645358bf9cc65623b17595432964608895b4b208676b73471334676ab0c16448ca19505e605d4515 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 943758400 256 0x66461b2b6471652859600650760b53543723350094414839040914a03b91351a3213945488731b735a124b6065d3a75676a57be3352108431b641a4176778926455a2acc2c5244a6118271459437474c72b3a39308956b08a1524e254813362aab445244731614c3524475754732286c957143d95282b5b45c7d55332a47229c (by decide) (by decide +kernel))
                  (checkedLeaf 945855552 256 0x37a430147846cd38664831658443755701664364587636a4b9242803298a6373398492913bb13994a0536a8670935c2191055146158b5916145165075173c257284723400177625222578116344b9705558b40342403253dc463633795527405b36982900d4537242986742745424325809a5b25c2263584a4cb51d754393675 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 947952704 256 0x25466733c6c2226467557a57014c6d2b68c472296243d5b396395a792484a96b4422335424a2b4392625545b34453577764372215b73712ab239957c5271b49315a08a0158b92650859055153402412947b6624f449e3842946630a47352335567e453281745a66496797653bbb0873596691167b677787b580b616335329a14 (by decide) (by decide +kernel))
                  (checkedLeaf 950049856 256 0x73cc55268450eb825da7824074a9603881b45289a9b3055563667a06b9906413a21855d658cb521e55330409b33344488dc2112335522134315c3630a491644b607dc4b7bb07383354a5551822332c5c3a76d44d657270256ca1426be544432226739863b5460d070673933a51267e7624350446049309144c470453689d21d0 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 952147008 256 0x06601a374b5a445774a45341674b3882586a2b3876aabd99855a30abb6b4b5256252436474c537070558644e78036982c24857368811700db3512872236553a40b927331528101362cb9947427365488482806703480a3c53644b673179b5793678728023571b353702308948078a687268344c21144844104a65b3ab334b567 (by decide) (by decide +kernel))
                  (checkedLeaf 954244160 256 0x502c5414168426630535193f5283052485540a20332444a42d62040160735752524637474416a35556262b244a958b5c27302378616372eb516a4650248743b942090856727b37770551d961c48b2a4cb6968522b697c4994655b2871be560713681827b752434b2a449b380d4841a936db8b610796ac545c33503e97261963b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 956341312 256 0x570497b14258cb095b8bd15629aa657441647247431602514238167294ba7c323a384562c765698171526895446b76b855b2764344084a9e6276b033b875150934721d54051c2358352b5752a3575588b3226a49702170325a833b75056a8c12332b9169167638564b271d96225127726337f74d9dd4770122646b3932a11176 (by decide) (by decide +kernel))
                  (checkedLeaf 958438464 256 0x5264ba65a2a03113534006462347394b6551711274068656574c9450b5927266d3215613e455a35613b4592c7330573655171028646a55789c9d29c98d5084910488044435945156762ea4435184592445694b9d02a1698826564686177613e474344965c2047697614447c144557535516946e9527634356604472465743377 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 960535616 256 0xbb2c282907604004353843394c455543a246b46572817a7018a33431b757b21a533406b50bb97a47ab763625b9b9a4330106542686244e983d11b4c564555a22a3659517504344538c62e6932eba87284370154a7636256a23b41223c40c1556513a85b66760d896688027c256c255973a82472a5751858343431933374405aa (by decide) (by decide +kernel))
                  (checkedLeaf 962632768 256 0x3565973755846c49027b180a2c358332b234b83b5950741eb544603026ab905605c1977654746792259054337b17361b59832461743357155b177b489479d3692b5a14384361b75139ac776a5c868361b395cb124b430805338666d19350ba73465d923646538423555430057717402213643b661831426a65706634b74d076b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 964729920 256 0x26234573674c0265b10572a2ba5e8cb5b0d4b362663375724252c5258246a884643e7964b6613442c4c3838643da3ae648e3e229be7bac4b132b410236c5685014b4897429b6695222763bb72244825c6655873b995641552b0f55a3a15a294bb28b195d68d32e441b894566c340568763b61a766720475c3952270633330446 (by decide) (by decide +kernel))
                  (checkedLeaf 966827072 256 0x5a55424c326b23c44782146865a53a006b78731708b85a534b2e17599a31c1021d461256d2d5570754395406251936a44504153e5434e24513732b2346812449924591043903d159084537a9c456754b543841842b3a08924d14f96455475c6233598174474199773435467a5062ca5817b82a424434908b3a45b08794301984 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 968924224 256 0x114d8665721986504787673268058428972b2bb424a423c750c2552212866572be845a241556478d6237392248b313437837345927a166023359d93b2914a0387b441335460353404b2452584433530e3e42968545350612267e270330063cd4647b644257c8dc7bb4134145836347601912035768d549356627462038846245 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 971021376 256 0x7e24538cbbd5d47036479d343a5958c848366516be95426592405377b325ccd455b45862b0985608c1533c72565468446938757e76523225b53b5633c008b33c54735a158656b166e707c81450e9399298756525b574327323b49440517336632a7832a25620939036287a388929545422548582c8252013a5ab366268d59143 (by decide) (by decide +kernel))
                  (checkedLeaf 973118528 256 0x4ba1b652b63650b534307935e7366044c0c39b656665b45352e6265830933489242258c25331b9b353003355360131b32c2358239267a549b86b146265524346663737b45036245d4343eb565475564c3ab47c879833737560c6125249836403b4b64778a4da413636451a94143645bc496ac7211a7b6c58b501a25330541412 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 975215680 256 0x96553c157c4360a334493844615a07447b071a1833646117b9d6e55aa471c4403db37e0207271714a13763d998426e880440266c093a175225738165185e033612721245910841574124f7547676d7087742597283c86707405323ba11842823287761c535025295b22043985ca529676573288ec45687bb4128d01662554082 (by decide) (by decide +kernel))
                  (checkedLeaf 977312832 256 0x4753b58790b46133750001386616220766114d662b4d947b9762452698162767836b7c23b3c8c3459143933b5290881361ba786174918686472767539084dc711676839453550863344a1865955ae36d152b2548773c2056610726436092245c723e27498668563b52a88695625205d4c3e40d37d43b08494636b86a39353957 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 979409984 256 0x697812a568168319a19b20491c1649ca8baa03820719813447435576214a8338b93ac673942ac7ed70d50921c87373348777d1b314a747535427c05662936769b48d3d41705c768434c953672b914673738546b447071b16302365716a5c5b316534711176d462525623545661766081a563534834a1c235b449b0546c6c01c4 (by decide) (by decide +kernel))
                  (checkedLeaf 981507136 256 0x3325488b3982040b6b15ac178561683c19494102d47b7757821402552b6542495184ba72318c96d4485866266061b83332037632643730c52869a378333592518301a22538473b0602a16a2437c3bb553830943b785b84282464be5272b2b519aa53c5562974535544a596a4171167b5633333181aa1b7571b612763b6608675 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 983604288 256 0x5b8885cc98539637362657537e7c662234146455346142431e72c3c36cb5469353830314a52835673c07233426632a48168527719242a1b01134d65241b26a728952125b63a3295b9a35825691b4444b561946476d7796349923a5923618167477537199d2344b72c20181a4330149d66e540a74a356743d9069c1393159493c (by decide) (by decide +kernel))
                  (checkedLeaf 985701440 256 0xb254268289725556983653126ab2966155872a354251e775bc596d5797a144393043a32641c853643ea3508504710234abc807c9b3a98435264583577238621a28141574b73132d945808681214b9525451232052d60478abb15c023672215b4640a3668348bb626259b965720c74495d98567528623545566484647279d9802 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 987798592 256 0x73704d19518dc3749557233db4669aa1a44335435683b681b6a484e5874457904b7132a16572a54432663084b833974878524931327339b2002330445623bc122442937420a4366c8749030b735335d237d466134a02b18063aa1524287475433c200153333376a222931715507379001ac63582360d4a57b75a3281475bb571 (by decide) (by decide +kernel))
                  (checkedLeaf 989895744 256 0x285014ab02324372c312c9120763283684240646255a405428c0bc37c25a5271c51b620d357355943245118044d760416c0548536298743d3565c926d7227687287634321a67630463086163495bdbb816372276517332314bb32c119a25233763559243388255c24e32324657a9023803b3364322b61423055a46025767b77a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 991992896 256 0x2634c2984956366a40558464252a9558643639778046087048216972022a942124295b41d6056a9214494237c606944e76b5b2905208470278b327263396333045577672665164932722842a6466a97da2627650040424136321544a19a6242670614d146264baa55a256862045717624a005176244bc6a15347531688c42186 (by decide) (by decide +kernel))
                  (checkedLeaf 994090048 256 0xac345501b63135306aba12343456891d95b8208a478145854769c1125004b4b23521323b157a350a4e90048717e8b2666217a279a2a7688d7874824c35041c355625734874a7b172a43249a6162b456a603434ae15487495057a5d65c3231b4b93d65762ca66b663743c138bd72212504fc75373d141b5324ae67c3b17880695 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 996187200 256 0x39573057230221132450e7a22634b2523432c46b24376363e427d68052a57565081c3630577b77ad478300437a822743b387cb12333c013456288963d02b7107b74870d276351784584273553334230650fab570232b5038620690386525373545758c256abb6484159432d43a7635305d24b463181a50657662c8440b516328 (by decide) (by decide +kernel))
                  (checkedLeaf 998284352 224 0xd65735d165342589473355f803e5400a748607126863a2c1364b94512520d840439417695d36661e500460651a4533614b779757101d3077c808b2c2371335075887d854295416613956ea470e4213b2a4603b65b30536e866eb8646a539534b1152761488b424d504009b30424cb734 (by decide) (by decide +kernel))))))))))

theorem treeRegion : Covers 40000 1000119360 := (covers_join
    part0
    part1)
end SevenDigits

theorem OMA.solution : OMA.R_oeis_a131615_R1.H1 := by
  intro k lo hi
  exact SevenDigits.treeRegion k lo (by omega)
