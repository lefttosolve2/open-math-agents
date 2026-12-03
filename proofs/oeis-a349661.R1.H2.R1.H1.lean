import OMAReductions.R_oeis_a349661_R1_H2_R1

-- Credit: @zxcipo753
/-!
The bit at position j of residue row r records the integer 256*j+r.
The first masks encode squares. The next two encode y²+2t² and
y²+2t(t+1)+1. Adding 2·4^k to the first family produces the even
z branch, and the second family already has an odd z witness. Lastly
a fourth power is added. Every materialized row is compared to the
underlying shifts and unions by kernel reduction. Exceptional targets
come with explicit coordinates, checked against the same equation.
-/
namespace Cover349

def modulus : ℕ := 256
def width : ℕ := 3906251
def cut (bits : ℕ) : ℕ := bits &&& (2^width-1)

-- Fill the offsets of a run of values of an increasing function.
def relative (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, a => let b := a+2^k
    relative f k a ||| (relative f k b <<< (f b-f a))

def squareRun (b : ℕ) : ℕ :=
  let f := fun t => (modulus*t+b)^2 / modulus
  (relative f 7 0) <<< (f 0)

def squareMask (r : ℕ) : ℕ :=
  (List.range modulus).foldl (fun out b =>
    if b^2%modulus=r then out ||| squareRun b else out) 0

def sums (term : ℕ → ℕ) (source : ℕ → ℕ) (count r : ℕ) : ℕ :=
  (List.range count).foldl (fun out i =>
    let t := term i
    let s := (r+modulus-t%modulus)%modulus
    out ||| (source s <<< ((s+t)/modulus))) 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
def sqCache (r : ℕ) : { b : ℕ // b = squareMask r } :=
  match r with
  | 0 => ⟨eval% squareMask 0, by decide +kernel⟩
  | 1 => ⟨eval% squareMask 1, by decide +kernel⟩
  | 2 => ⟨0, by decide +kernel⟩
  | 3 => ⟨0, by decide +kernel⟩
  | 4 => ⟨eval% squareMask 4, by decide +kernel⟩
  | 5 => ⟨0, by decide +kernel⟩
  | 6 => ⟨0, by decide +kernel⟩
  | 7 => ⟨0, by decide +kernel⟩
  | 8 => ⟨0, by decide +kernel⟩
  | 9 => ⟨eval% squareMask 9, by decide +kernel⟩
  | 10 => ⟨0, by decide +kernel⟩
  | 11 => ⟨0, by decide +kernel⟩
  | 12 => ⟨0, by decide +kernel⟩
  | 13 => ⟨0, by decide +kernel⟩
  | 14 => ⟨0, by decide +kernel⟩
  | 15 => ⟨0, by decide +kernel⟩
  | 16 => ⟨eval% squareMask 16, by decide +kernel⟩
  | 17 => ⟨eval% squareMask 17, by decide +kernel⟩
  | 18 => ⟨0, by decide +kernel⟩
  | 19 => ⟨0, by decide +kernel⟩
  | 20 => ⟨0, by decide +kernel⟩
  | 21 => ⟨0, by decide +kernel⟩
  | 22 => ⟨0, by decide +kernel⟩
  | 23 => ⟨0, by decide +kernel⟩
  | 24 => ⟨0, by decide +kernel⟩
  | 25 => ⟨eval% squareMask 25, by decide +kernel⟩
  | 26 => ⟨0, by decide +kernel⟩
  | 27 => ⟨0, by decide +kernel⟩
  | 28 => ⟨0, by decide +kernel⟩
  | 29 => ⟨0, by decide +kernel⟩
  | 30 => ⟨0, by decide +kernel⟩
  | 31 => ⟨0, by decide +kernel⟩
  | 32 => ⟨0, by decide +kernel⟩
  | 33 => ⟨eval% squareMask 33, by decide +kernel⟩
  | 34 => ⟨0, by decide +kernel⟩
  | 35 => ⟨0, by decide +kernel⟩
  | 36 => ⟨eval% squareMask 36, by decide +kernel⟩
  | 37 => ⟨0, by decide +kernel⟩
  | 38 => ⟨0, by decide +kernel⟩
  | 39 => ⟨0, by decide +kernel⟩
  | 40 => ⟨0, by decide +kernel⟩
  | 41 => ⟨eval% squareMask 41, by decide +kernel⟩
  | 42 => ⟨0, by decide +kernel⟩
  | 43 => ⟨0, by decide +kernel⟩
  | 44 => ⟨0, by decide +kernel⟩
  | 45 => ⟨0, by decide +kernel⟩
  | 46 => ⟨0, by decide +kernel⟩
  | 47 => ⟨0, by decide +kernel⟩
  | 48 => ⟨0, by decide +kernel⟩
  | 49 => ⟨eval% squareMask 49, by decide +kernel⟩
  | 50 => ⟨0, by decide +kernel⟩
  | 51 => ⟨0, by decide +kernel⟩
  | 52 => ⟨0, by decide +kernel⟩
  | 53 => ⟨0, by decide +kernel⟩
  | 54 => ⟨0, by decide +kernel⟩
  | 55 => ⟨0, by decide +kernel⟩
  | 56 => ⟨0, by decide +kernel⟩
  | 57 => ⟨eval% squareMask 57, by decide +kernel⟩
  | 58 => ⟨0, by decide +kernel⟩
  | 59 => ⟨0, by decide +kernel⟩
  | 60 => ⟨0, by decide +kernel⟩
  | 61 => ⟨0, by decide +kernel⟩
  | 62 => ⟨0, by decide +kernel⟩
  | 63 => ⟨0, by decide +kernel⟩
  | 64 => ⟨eval% squareMask 64, by decide +kernel⟩
  | 65 => ⟨eval% squareMask 65, by decide +kernel⟩
  | 66 => ⟨0, by decide +kernel⟩
  | 67 => ⟨0, by decide +kernel⟩
  | 68 => ⟨eval% squareMask 68, by decide +kernel⟩
  | 69 => ⟨0, by decide +kernel⟩
  | 70 => ⟨0, by decide +kernel⟩
  | 71 => ⟨0, by decide +kernel⟩
  | 72 => ⟨0, by decide +kernel⟩
  | 73 => ⟨eval% squareMask 73, by decide +kernel⟩
  | 74 => ⟨0, by decide +kernel⟩
  | 75 => ⟨0, by decide +kernel⟩
  | 76 => ⟨0, by decide +kernel⟩
  | 77 => ⟨0, by decide +kernel⟩
  | 78 => ⟨0, by decide +kernel⟩
  | 79 => ⟨0, by decide +kernel⟩
  | 80 => ⟨0, by decide +kernel⟩
  | 81 => ⟨eval% squareMask 81, by decide +kernel⟩
  | 82 => ⟨0, by decide +kernel⟩
  | 83 => ⟨0, by decide +kernel⟩
  | 84 => ⟨0, by decide +kernel⟩
  | 85 => ⟨0, by decide +kernel⟩
  | 86 => ⟨0, by decide +kernel⟩
  | 87 => ⟨0, by decide +kernel⟩
  | 88 => ⟨0, by decide +kernel⟩
  | 89 => ⟨eval% squareMask 89, by decide +kernel⟩
  | 90 => ⟨0, by decide +kernel⟩
  | 91 => ⟨0, by decide +kernel⟩
  | 92 => ⟨0, by decide +kernel⟩
  | 93 => ⟨0, by decide +kernel⟩
  | 94 => ⟨0, by decide +kernel⟩
  | 95 => ⟨0, by decide +kernel⟩
  | 96 => ⟨0, by decide +kernel⟩
  | 97 => ⟨eval% squareMask 97, by decide +kernel⟩
  | 98 => ⟨0, by decide +kernel⟩
  | 99 => ⟨0, by decide +kernel⟩
  | 100 => ⟨eval% squareMask 100, by decide +kernel⟩
  | 101 => ⟨0, by decide +kernel⟩
  | 102 => ⟨0, by decide +kernel⟩
  | 103 => ⟨0, by decide +kernel⟩
  | 104 => ⟨0, by decide +kernel⟩
  | 105 => ⟨eval% squareMask 105, by decide +kernel⟩
  | 106 => ⟨0, by decide +kernel⟩
  | 107 => ⟨0, by decide +kernel⟩
  | 108 => ⟨0, by decide +kernel⟩
  | 109 => ⟨0, by decide +kernel⟩
  | 110 => ⟨0, by decide +kernel⟩
  | 111 => ⟨0, by decide +kernel⟩
  | 112 => ⟨0, by decide +kernel⟩
  | 113 => ⟨eval% squareMask 113, by decide +kernel⟩
  | 114 => ⟨0, by decide +kernel⟩
  | 115 => ⟨0, by decide +kernel⟩
  | 116 => ⟨0, by decide +kernel⟩
  | 117 => ⟨0, by decide +kernel⟩
  | 118 => ⟨0, by decide +kernel⟩
  | 119 => ⟨0, by decide +kernel⟩
  | 120 => ⟨0, by decide +kernel⟩
  | 121 => ⟨eval% squareMask 121, by decide +kernel⟩
  | 122 => ⟨0, by decide +kernel⟩
  | 123 => ⟨0, by decide +kernel⟩
  | 124 => ⟨0, by decide +kernel⟩
  | 125 => ⟨0, by decide +kernel⟩
  | 126 => ⟨0, by decide +kernel⟩
  | 127 => ⟨0, by decide +kernel⟩
  | 128 => ⟨0, by decide +kernel⟩
  | 129 => ⟨eval% squareMask 129, by decide +kernel⟩
  | 130 => ⟨0, by decide +kernel⟩
  | 131 => ⟨0, by decide +kernel⟩
  | 132 => ⟨eval% squareMask 132, by decide +kernel⟩
  | 133 => ⟨0, by decide +kernel⟩
  | 134 => ⟨0, by decide +kernel⟩
  | 135 => ⟨0, by decide +kernel⟩
  | 136 => ⟨0, by decide +kernel⟩
  | 137 => ⟨eval% squareMask 137, by decide +kernel⟩
  | 138 => ⟨0, by decide +kernel⟩
  | 139 => ⟨0, by decide +kernel⟩
  | 140 => ⟨0, by decide +kernel⟩
  | 141 => ⟨0, by decide +kernel⟩
  | 142 => ⟨0, by decide +kernel⟩
  | 143 => ⟨0, by decide +kernel⟩
  | 144 => ⟨eval% squareMask 144, by decide +kernel⟩
  | 145 => ⟨eval% squareMask 145, by decide +kernel⟩
  | 146 => ⟨0, by decide +kernel⟩
  | 147 => ⟨0, by decide +kernel⟩
  | 148 => ⟨0, by decide +kernel⟩
  | 149 => ⟨0, by decide +kernel⟩
  | 150 => ⟨0, by decide +kernel⟩
  | 151 => ⟨0, by decide +kernel⟩
  | 152 => ⟨0, by decide +kernel⟩
  | 153 => ⟨eval% squareMask 153, by decide +kernel⟩
  | 154 => ⟨0, by decide +kernel⟩
  | 155 => ⟨0, by decide +kernel⟩
  | 156 => ⟨0, by decide +kernel⟩
  | 157 => ⟨0, by decide +kernel⟩
  | 158 => ⟨0, by decide +kernel⟩
  | 159 => ⟨0, by decide +kernel⟩
  | 160 => ⟨0, by decide +kernel⟩
  | 161 => ⟨eval% squareMask 161, by decide +kernel⟩
  | 162 => ⟨0, by decide +kernel⟩
  | 163 => ⟨0, by decide +kernel⟩
  | 164 => ⟨eval% squareMask 164, by decide +kernel⟩
  | 165 => ⟨0, by decide +kernel⟩
  | 166 => ⟨0, by decide +kernel⟩
  | 167 => ⟨0, by decide +kernel⟩
  | 168 => ⟨0, by decide +kernel⟩
  | 169 => ⟨eval% squareMask 169, by decide +kernel⟩
  | 170 => ⟨0, by decide +kernel⟩
  | 171 => ⟨0, by decide +kernel⟩
  | 172 => ⟨0, by decide +kernel⟩
  | 173 => ⟨0, by decide +kernel⟩
  | 174 => ⟨0, by decide +kernel⟩
  | 175 => ⟨0, by decide +kernel⟩
  | 176 => ⟨0, by decide +kernel⟩
  | 177 => ⟨eval% squareMask 177, by decide +kernel⟩
  | 178 => ⟨0, by decide +kernel⟩
  | 179 => ⟨0, by decide +kernel⟩
  | 180 => ⟨0, by decide +kernel⟩
  | 181 => ⟨0, by decide +kernel⟩
  | 182 => ⟨0, by decide +kernel⟩
  | 183 => ⟨0, by decide +kernel⟩
  | 184 => ⟨0, by decide +kernel⟩
  | 185 => ⟨eval% squareMask 185, by decide +kernel⟩
  | 186 => ⟨0, by decide +kernel⟩
  | 187 => ⟨0, by decide +kernel⟩
  | 188 => ⟨0, by decide +kernel⟩
  | 189 => ⟨0, by decide +kernel⟩
  | 190 => ⟨0, by decide +kernel⟩
  | 191 => ⟨0, by decide +kernel⟩
  | 192 => ⟨0, by decide +kernel⟩
  | 193 => ⟨eval% squareMask 193, by decide +kernel⟩
  | 194 => ⟨0, by decide +kernel⟩
  | 195 => ⟨0, by decide +kernel⟩
  | 196 => ⟨eval% squareMask 196, by decide +kernel⟩
  | 197 => ⟨0, by decide +kernel⟩
  | 198 => ⟨0, by decide +kernel⟩
  | 199 => ⟨0, by decide +kernel⟩
  | 200 => ⟨0, by decide +kernel⟩
  | 201 => ⟨eval% squareMask 201, by decide +kernel⟩
  | 202 => ⟨0, by decide +kernel⟩
  | 203 => ⟨0, by decide +kernel⟩
  | 204 => ⟨0, by decide +kernel⟩
  | 205 => ⟨0, by decide +kernel⟩
  | 206 => ⟨0, by decide +kernel⟩
  | 207 => ⟨0, by decide +kernel⟩
  | 208 => ⟨0, by decide +kernel⟩
  | 209 => ⟨eval% squareMask 209, by decide +kernel⟩
  | 210 => ⟨0, by decide +kernel⟩
  | 211 => ⟨0, by decide +kernel⟩
  | 212 => ⟨0, by decide +kernel⟩
  | 213 => ⟨0, by decide +kernel⟩
  | 214 => ⟨0, by decide +kernel⟩
  | 215 => ⟨0, by decide +kernel⟩
  | 216 => ⟨0, by decide +kernel⟩
  | 217 => ⟨eval% squareMask 217, by decide +kernel⟩
  | 218 => ⟨0, by decide +kernel⟩
  | 219 => ⟨0, by decide +kernel⟩
  | 220 => ⟨0, by decide +kernel⟩
  | 221 => ⟨0, by decide +kernel⟩
  | 222 => ⟨0, by decide +kernel⟩
  | 223 => ⟨0, by decide +kernel⟩
  | 224 => ⟨0, by decide +kernel⟩
  | 225 => ⟨eval% squareMask 225, by decide +kernel⟩
  | 226 => ⟨0, by decide +kernel⟩
  | 227 => ⟨0, by decide +kernel⟩
  | 228 => ⟨eval% squareMask 228, by decide +kernel⟩
  | 229 => ⟨0, by decide +kernel⟩
  | 230 => ⟨0, by decide +kernel⟩
  | 231 => ⟨0, by decide +kernel⟩
  | 232 => ⟨0, by decide +kernel⟩
  | 233 => ⟨eval% squareMask 233, by decide +kernel⟩
  | 234 => ⟨0, by decide +kernel⟩
  | 235 => ⟨0, by decide +kernel⟩
  | 236 => ⟨0, by decide +kernel⟩
  | 237 => ⟨0, by decide +kernel⟩
  | 238 => ⟨0, by decide +kernel⟩
  | 239 => ⟨0, by decide +kernel⟩
  | 240 => ⟨0, by decide +kernel⟩
  | 241 => ⟨eval% squareMask 241, by decide +kernel⟩
  | 242 => ⟨0, by decide +kernel⟩
  | 243 => ⟨0, by decide +kernel⟩
  | 244 => ⟨0, by decide +kernel⟩
  | 245 => ⟨0, by decide +kernel⟩
  | 246 => ⟨0, by decide +kernel⟩
  | 247 => ⟨0, by decide +kernel⟩
  | 248 => ⟨0, by decide +kernel⟩
  | 249 => ⟨eval% squareMask 249, by decide +kernel⟩
  | 250 => ⟨0, by decide +kernel⟩
  | 251 => ⟨0, by decide +kernel⟩
  | 252 => ⟨0, by decide +kernel⟩
  | 253 => ⟨0, by decide +kernel⟩
  | 254 => ⟨0, by decide +kernel⟩
  | 255 => ⟨0, by decide +kernel⟩
  | r => ⟨squareMask r,rfl⟩

def sq (r : ℕ) := (sqCache r).1

def oddZ (k r : ℕ) : ℕ := cut (sums (fun t => 2*t*(t+1)+1) sq k r)
def evenZ (k r : ℕ) : ℕ := cut (sums (fun t => 2*t^2) sq k r)

private theorem rel_sound (f : ℕ → ℕ) (hf : Monotone f) (d a j : ℕ)
    (h : (relative f d a).testBit j = true) : ∃ i, f i = j+f a := by
  induction d generalizing a j with
  | zero =>
    have hz : j=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨a,by omega⟩
  | succ d ih =>
    simp only [relative, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · exact ih a j h
    · obtain ⟨i,hi⟩ := ih (a+2^d) _ h
      have hfa : f a ≤ f (a+2^d) := hf (Nat.le_add_right ..)
      exact ⟨i,by omega⟩

theorem fold_sound {α : Type} (l : List α) (term : α → ℕ) (z j : ℕ)
    (h : (l.foldl (fun a i => a ||| term i) z).testBit j = true) :
    z.testBit j=true ∨ ∃ i ∈ l, (term i).testBit j=true := by
  induction l generalizing z with
  | nil => exact Or.inl h
  | cons i l ih =>
    rcases ih (z ||| term i) h with h | ⟨v,hv,hb⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      exact h.imp_right fun hi => ⟨i,List.mem_cons_self,hi⟩
    · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,hb⟩

theorem square_sound (r j : ℕ) (h : (sq r).testBit j=true) :
    ∃ y, y^2=modulus*j+r := by
  change (sqCache r).val.testBit j=true at h
  rw [(sqCache r).property] at h
  let pick := fun b : ℕ => if b^2%modulus=r then squareRun b else 0
  have heq : squareMask r = (List.range modulus).foldl (fun out b => out ||| pick b) 0 := by
    unfold squareMask
    congr 1
    funext u b
    dsimp [pick]
    split <;> simp
  rw [heq] at h
  obtain h|⟨b,hb,ht⟩ := fold_sound _ _ _ _ h
  · simp at h
  by_cases hr : b^2 % modulus=r
  · simp only [pick,hr,if_true,squareRun, Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
    let f := fun t : ℕ => (modulus*t+b)^2 / modulus
    have hf : Monotone f := fun i j hi => Nat.div_le_div_right (Nat.pow_le_pow_left (by unfold modulus; omega) 2)
    obtain ⟨i,hi⟩ := rel_sound f hf 7 0 _ ht.2
    have hle : f 0 ≤ j := ht.1
    change f i = (j - f 0) + f 0 at hi
    have hi' : f i = j := by omega
    have hm : (modulus*i+b)^2 % modulus=r := by
      simpa only [Nat.pow_mod, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] using hr
    have di := Nat.mod_add_div ((modulus*i+b)^2) modulus
    exact ⟨modulus*i+b,by change (modulus*i+b)^2 / modulus=j at hi'; rw [hm,hi'] at di; omega⟩
  · simp [pick,hr] at ht

theorem sums_sound {term source : ℕ → ℕ} (count r j : ℕ) (hr : r < modulus)
    (h : (sums term source count r).testBit j=true) :
    ∃ i < count, ∃ s < modulus, ∃ q, (source s).testBit q=true ∧
      term i + (modulus*q+s) = modulus*j+r := by
  let residue := fun i => (r+modulus-term i%modulus)%modulus
  let mask := fun i => source (residue i) <<< ((residue i + term i)/modulus)
  have hh : ((List.range count).foldl (fun o i => o ||| mask i) 0).testBit j=true := h
  obtain bad|⟨i,hi,hit⟩ := fold_sound _ _ _ _ hh
  · simp at bad
  dsimp only [mask] at hit
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  have hs : residue i < modulus := Nat.mod_lt _ (by decide)
  have rem : (residue i + term i) % modulus = r := by
    dsimp [residue,modulus] at *
    omega
  obtain ⟨hle,hq⟩ := hit
  refine ⟨i, List.mem_range.mp hi, residue i,hs, j - (residue i+term i)/modulus,hq,?_⟩
  dsimp [modulus] at *
  omega

private theorem cut_sound {b j : ℕ} (h : (cut b).testBit j=true) : b.testBit j=true := by
  simp only [cut,Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1

def Binary (u : ℕ) : Prop := ∃ y t : ℕ, u=y^2+2*t^2
def OddBinary (u : ℕ) : Prop := ∃ y t : ℕ, u=y^2+2*t*(t+1)+1
def Three (u : ℕ) : Prop := ∃ y z w : ℕ, 2*y^2+z^2+4^w=2*u
def Repr (n : ℕ) : Prop := ∃ x y z w : ℕ, 2*x^4+2*y^2+z^2+4^w=2*n

theorem odd_sound {k r j : ℕ} (hr : r < modulus) (h : (oddZ k r).testBit j=true) : OddBinary (modulus*j+r) := by
  obtain ⟨t,_,s,_,q,hit,eq⟩ := sums_sound _ _ _ hr (cut_sound h)
  obtain ⟨y,hy⟩ := square_sound s q hit
  refine ⟨y,t,?_⟩
  change 2*t*(t+1)+1 + (modulus*q+s) = modulus*j+r at eq
  omega

theorem even_sound {k r j : ℕ} (hr : r < modulus) (h : (evenZ k r).testBit j=true) : Binary (modulus*j+r) := by
  obtain ⟨t,_,s,_,q,hit,eq⟩ := sums_sound _ _ _ hr (cut_sound h)
  obtain ⟨y,hy⟩ := square_sound s q hit
  refine ⟨y,t,?_⟩
  change 2*t^2 + (modulus*q+s) = modulus*j+r at eq
  omega

def compose (o e : ℕ → ℕ) (r : ℕ) := o r ||| cut (sums (fun a => 2*4^a) e 15 r)
theorem compose_sound (o e : ℕ → ℕ)
    (ho : ∀ r j, r < modulus → (o r).testBit j=true → OddBinary (modulus*j+r))
    (he : ∀ r j, r < modulus → (e r).testBit j=true → Binary (modulus*j+r))
    {r j : ℕ} (hr : r < modulus) (h : (compose o e r).testBit j=true) : Three (modulus*j+r) := by
  rw [compose,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨y,t,ht⟩ := ho _ _ hr h
    exact ⟨y,2*t+1,0,by rw [ht]; ring⟩
  · obtain ⟨a,_,s,hs,q,hit,eq⟩ := sums_sound _ _ _ hr (cut_sound h)
    obtain ⟨y,t,ht⟩ := he _ _ hs hit
    refine ⟨y,2*t,a+1,?_⟩
    change 2*4^a + (modulus*q+s) = modulus*j+r at eq
    rw [← eq,ht,pow_succ]; ring

def finalMask (combined : ℕ → ℕ) (r : ℕ) := cut (sums (fun a => a^4) combined 178 r)
theorem final_sound (e : ℕ → ℕ)
    (he : ∀ r j, r < modulus → (e r).testBit j=true → Three (modulus*j+r))
    {r j : ℕ} (hr : r < modulus) (h : (finalMask e r).testBit j=true) : Repr (modulus*j+r) := by
  obtain ⟨x,_,s,hs,q,hit,eq⟩ := sums_sound _ _ _ hr (cut_sound h)
  obtain ⟨y,z,w,ht⟩ := he _ _ hs hit
  refine ⟨x,y,z,w,?_⟩
  change x^4 + (modulus*q+s) = modulus*j+r at eq
  rw [← eq]; omega

private def recordBit (r v : ℕ) : ℕ :=
  let j := v % 2^22
  let x := (v >>> 22) % 2^8
  let y := (v >>> 30) % 2^15
  let z := (v >>> 45) % 2^16
  let w := v >>> 61
  if 2*x^4+2*y^2+z^2+4^w = 2*(modulus*j+r) then 1 <<< j else 0

def exceptionMask (r data count : ℕ) := (List.range count).foldl
  (fun out i => out ||| recordBit r ((data >>> (i*65)) % 2^65)) 0

theorem exc_sound (r data count j : ℕ)
    (h : (exceptionMask r data count).testBit j=true) : Repr (modulus*j+r) := by
  let get := fun i => (data >>> (i*65)) % 2^65
  have hh : ((List.range count).foldl (fun out i => out ||| recordBit r (get i)) 0).testBit j=true := h
  obtain no|⟨i,_,hit⟩ := fold_sound _ _ _ _ hh
  · simp at no
  dsimp only [recordBit] at hit
  split at hit
  · rename_i good
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hit
    have eq : j = get i % 2^22 := by omega
    rw [eq]
    exact ⟨_,_,_,_,good⟩
  · simp at hit

def desired (r : ℕ) : ℕ :=
  (2^((1000000000-r)/modulus+1)-1) ^^^ (2^((1000000-r)/modulus+1)-1)

theorem desired_hit {n r j : ℕ} (hr : r < modulus) (low : 1000000 < n) (hi : n ≤ 1000000000)
    (eq : n=modulus*j+r) : (desired r).testBit j=true := by
  have a : j < (1000000000-r)/modulus+1 := by dsimp [modulus] at *; omega
  have b : ¬ j < (1000000-r)/modulus+1 := by dsimp [modulus] at *; omega
  simp [desired,Nat.testBit_xor,a,b]

theorem union_hit {bothM finalM r j : ℕ}
    (cert : (bothM ||| finalM) &&& desired r = desired r)
    (hit : (desired r).testBit j=true) : bothM.testBit j=true ∨ finalM.testBit j=true := by
  have vals := congrArg (fun k : ℕ => k.testBit j) cert
  simp only [Nat.testBit_and,Nat.testBit_or,hit,Bool.and_true,Bool.or_eq_true] at vals
  exact vals


private def oddChecked (r k value : ℕ) (hr : r < modulus) (eq : value = oddZ k r) :
    {b : ℕ // ∀ j, b.testBit j=true → OddBinary (modulus*j+r)} :=
  ⟨value, fun j h => odd_sound hr (eq ▸ h)⟩
private def evenChecked (r k value : ℕ) (hr : r < modulus) (eq : value = evenZ k r) :
    {b : ℕ // ∀ j, b.testBit j=true → Binary (modulus*j+r)} :=
  ⟨value, fun j h => even_sound hr (eq ▸ h)⟩
private def o1 : ℕ := eval% oddZ 513 1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho1 : o1 = oddZ 513 1 := by decide +kernel
private def o2 : ℕ := eval% oddZ 513 2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho2 : o2 = oddZ 513 2 := by decide +kernel
private def o5 : ℕ := eval% oddZ 513 5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho5 : o5 = oddZ 513 5 := by decide +kernel
private def o6 : ℕ := eval% oddZ 513 6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho6 : o6 = oddZ 513 6 := by decide +kernel
private def o9 : ℕ := eval% oddZ 513 9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho9 : o9 = oddZ 513 9 := by decide +kernel
private def o10 : ℕ := eval% oddZ 513 10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho10 : o10 = oddZ 513 10 := by decide +kernel
private def o13 : ℕ := eval% oddZ 513 13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho13 : o13 = oddZ 513 13 := by decide +kernel
private def o14 : ℕ := eval% oddZ 2049 14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho14 : o14 = oddZ 2049 14 := by decide +kernel
private def o17 : ℕ := eval% oddZ 513 17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho17 : o17 = oddZ 513 17 := by decide +kernel
private def o18 : ℕ := eval% oddZ 513 18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho18 : o18 = oddZ 513 18 := by decide +kernel
private def o21 : ℕ := eval% oddZ 513 21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho21 : o21 = oddZ 513 21 := by decide +kernel
private def o22 : ℕ := eval% oddZ 513 22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho22 : o22 = oddZ 513 22 := by decide +kernel
private def o25 : ℕ := eval% oddZ 513 25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho25 : o25 = oddZ 513 25 := by decide +kernel
private def o26 : ℕ := eval% oddZ 513 26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho26 : o26 = oddZ 513 26 := by decide +kernel
private def o29 : ℕ := eval% oddZ 513 29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho29 : o29 = oddZ 513 29 := by decide +kernel
private def o30 : ℕ := eval% oddZ 2049 30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho30 : o30 = oddZ 2049 30 := by decide +kernel
private def o33 : ℕ := eval% oddZ 513 33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho33 : o33 = oddZ 513 33 := by decide +kernel
private def o34 : ℕ := eval% oddZ 513 34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho34 : o34 = oddZ 513 34 := by decide +kernel
private def o37 : ℕ := eval% oddZ 513 37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho37 : o37 = oddZ 513 37 := by decide +kernel
private def o38 : ℕ := eval% oddZ 513 38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho38 : o38 = oddZ 513 38 := by decide +kernel
private def o41 : ℕ := eval% oddZ 513 41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho41 : o41 = oddZ 513 41 := by decide +kernel
private def o42 : ℕ := eval% oddZ 513 42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho42 : o42 = oddZ 513 42 := by decide +kernel
private def o45 : ℕ := eval% oddZ 513 45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho45 : o45 = oddZ 513 45 := by decide +kernel
private def o46 : ℕ := eval% oddZ 2049 46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho46 : o46 = oddZ 2049 46 := by decide +kernel
private def o49 : ℕ := eval% oddZ 513 49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho49 : o49 = oddZ 513 49 := by decide +kernel
private def o50 : ℕ := eval% oddZ 513 50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho50 : o50 = oddZ 513 50 := by decide +kernel
private def o53 : ℕ := eval% oddZ 513 53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho53 : o53 = oddZ 513 53 := by decide +kernel
private def o54 : ℕ := eval% oddZ 513 54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho54 : o54 = oddZ 513 54 := by decide +kernel
private def o57 : ℕ := eval% oddZ 513 57
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho57 : o57 = oddZ 513 57 := by decide +kernel
private def o58 : ℕ := eval% oddZ 513 58
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho58 : o58 = oddZ 513 58 := by decide +kernel
private def o61 : ℕ := eval% oddZ 513 61
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho61 : o61 = oddZ 513 61 := by decide +kernel
private def o62 : ℕ := eval% oddZ 2049 62
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho62 : o62 = oddZ 2049 62 := by decide +kernel
private def o65 : ℕ := eval% oddZ 513 65
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho65 : o65 = oddZ 513 65 := by decide +kernel
private def o66 : ℕ := eval% oddZ 513 66
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho66 : o66 = oddZ 513 66 := by decide +kernel
private def o69 : ℕ := eval% oddZ 513 69
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho69 : o69 = oddZ 513 69 := by decide +kernel
private def o70 : ℕ := eval% oddZ 513 70
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho70 : o70 = oddZ 513 70 := by decide +kernel
private def o73 : ℕ := eval% oddZ 513 73
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho73 : o73 = oddZ 513 73 := by decide +kernel
private def o74 : ℕ := eval% oddZ 513 74
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho74 : o74 = oddZ 513 74 := by decide +kernel
private def o77 : ℕ := eval% oddZ 513 77
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho77 : o77 = oddZ 513 77 := by decide +kernel
private def o78 : ℕ := eval% oddZ 2049 78
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho78 : o78 = oddZ 2049 78 := by decide +kernel
private def o81 : ℕ := eval% oddZ 513 81
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho81 : o81 = oddZ 513 81 := by decide +kernel
private def o82 : ℕ := eval% oddZ 513 82
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho82 : o82 = oddZ 513 82 := by decide +kernel
private def o85 : ℕ := eval% oddZ 513 85
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho85 : o85 = oddZ 513 85 := by decide +kernel
private def o86 : ℕ := eval% oddZ 513 86
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho86 : o86 = oddZ 513 86 := by decide +kernel
private def o89 : ℕ := eval% oddZ 513 89
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho89 : o89 = oddZ 513 89 := by decide +kernel
private def o90 : ℕ := eval% oddZ 513 90
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho90 : o90 = oddZ 513 90 := by decide +kernel
private def o93 : ℕ := eval% oddZ 513 93
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho93 : o93 = oddZ 513 93 := by decide +kernel
private def o94 : ℕ := eval% oddZ 2049 94
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho94 : o94 = oddZ 2049 94 := by decide +kernel
private def o97 : ℕ := eval% oddZ 513 97
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho97 : o97 = oddZ 513 97 := by decide +kernel
private def o98 : ℕ := eval% oddZ 513 98
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho98 : o98 = oddZ 513 98 := by decide +kernel
private def o101 : ℕ := eval% oddZ 513 101
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho101 : o101 = oddZ 513 101 := by decide +kernel
private def o102 : ℕ := eval% oddZ 513 102
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho102 : o102 = oddZ 513 102 := by decide +kernel
private def o105 : ℕ := eval% oddZ 513 105
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho105 : o105 = oddZ 513 105 := by decide +kernel
private def o106 : ℕ := eval% oddZ 513 106
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho106 : o106 = oddZ 513 106 := by decide +kernel
private def o109 : ℕ := eval% oddZ 513 109
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho109 : o109 = oddZ 513 109 := by decide +kernel
private def o110 : ℕ := eval% oddZ 2049 110
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho110 : o110 = oddZ 2049 110 := by decide +kernel
private def o113 : ℕ := eval% oddZ 513 113
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho113 : o113 = oddZ 513 113 := by decide +kernel
private def o114 : ℕ := eval% oddZ 513 114
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho114 : o114 = oddZ 513 114 := by decide +kernel
private def o117 : ℕ := eval% oddZ 513 117
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho117 : o117 = oddZ 513 117 := by decide +kernel
private def o118 : ℕ := eval% oddZ 513 118
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho118 : o118 = oddZ 513 118 := by decide +kernel
private def o121 : ℕ := eval% oddZ 513 121
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho121 : o121 = oddZ 513 121 := by decide +kernel
private def o122 : ℕ := eval% oddZ 513 122
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho122 : o122 = oddZ 513 122 := by decide +kernel
private def o125 : ℕ := eval% oddZ 513 125
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho125 : o125 = oddZ 513 125 := by decide +kernel
private def o126 : ℕ := eval% oddZ 2049 126
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho126 : o126 = oddZ 2049 126 := by decide +kernel
private def o129 : ℕ := eval% oddZ 513 129
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho129 : o129 = oddZ 513 129 := by decide +kernel
private def o130 : ℕ := eval% oddZ 513 130
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho130 : o130 = oddZ 513 130 := by decide +kernel
private def o133 : ℕ := eval% oddZ 513 133
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho133 : o133 = oddZ 513 133 := by decide +kernel
private def o134 : ℕ := eval% oddZ 513 134
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho134 : o134 = oddZ 513 134 := by decide +kernel
private def o137 : ℕ := eval% oddZ 513 137
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho137 : o137 = oddZ 513 137 := by decide +kernel
private def o138 : ℕ := eval% oddZ 513 138
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho138 : o138 = oddZ 513 138 := by decide +kernel
private def o141 : ℕ := eval% oddZ 513 141
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho141 : o141 = oddZ 513 141 := by decide +kernel
private def o142 : ℕ := eval% oddZ 2049 142
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho142 : o142 = oddZ 2049 142 := by decide +kernel
private def o145 : ℕ := eval% oddZ 513 145
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho145 : o145 = oddZ 513 145 := by decide +kernel
private def o146 : ℕ := eval% oddZ 513 146
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho146 : o146 = oddZ 513 146 := by decide +kernel
private def o149 : ℕ := eval% oddZ 513 149
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho149 : o149 = oddZ 513 149 := by decide +kernel
private def o150 : ℕ := eval% oddZ 513 150
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho150 : o150 = oddZ 513 150 := by decide +kernel
private def o153 : ℕ := eval% oddZ 513 153
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho153 : o153 = oddZ 513 153 := by decide +kernel
private def o154 : ℕ := eval% oddZ 513 154
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho154 : o154 = oddZ 513 154 := by decide +kernel
private def o157 : ℕ := eval% oddZ 513 157
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho157 : o157 = oddZ 513 157 := by decide +kernel
private def o158 : ℕ := eval% oddZ 2049 158
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho158 : o158 = oddZ 2049 158 := by decide +kernel
private def o161 : ℕ := eval% oddZ 513 161
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho161 : o161 = oddZ 513 161 := by decide +kernel
private def o162 : ℕ := eval% oddZ 513 162
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho162 : o162 = oddZ 513 162 := by decide +kernel
private def o165 : ℕ := eval% oddZ 513 165
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho165 : o165 = oddZ 513 165 := by decide +kernel
private def o166 : ℕ := eval% oddZ 513 166
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho166 : o166 = oddZ 513 166 := by decide +kernel
private def o169 : ℕ := eval% oddZ 513 169
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho169 : o169 = oddZ 513 169 := by decide +kernel
private def o170 : ℕ := eval% oddZ 513 170
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho170 : o170 = oddZ 513 170 := by decide +kernel
private def o173 : ℕ := eval% oddZ 513 173
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho173 : o173 = oddZ 513 173 := by decide +kernel
private def o174 : ℕ := eval% oddZ 2049 174
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho174 : o174 = oddZ 2049 174 := by decide +kernel
private def o177 : ℕ := eval% oddZ 513 177
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho177 : o177 = oddZ 513 177 := by decide +kernel
private def o178 : ℕ := eval% oddZ 513 178
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho178 : o178 = oddZ 513 178 := by decide +kernel
private def o181 : ℕ := eval% oddZ 513 181
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho181 : o181 = oddZ 513 181 := by decide +kernel
private def o182 : ℕ := eval% oddZ 513 182
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho182 : o182 = oddZ 513 182 := by decide +kernel
private def o185 : ℕ := eval% oddZ 513 185
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho185 : o185 = oddZ 513 185 := by decide +kernel
private def o186 : ℕ := eval% oddZ 513 186
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho186 : o186 = oddZ 513 186 := by decide +kernel
private def o189 : ℕ := eval% oddZ 513 189
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho189 : o189 = oddZ 513 189 := by decide +kernel
private def o190 : ℕ := eval% oddZ 2049 190
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho190 : o190 = oddZ 2049 190 := by decide +kernel
private def o193 : ℕ := eval% oddZ 513 193
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho193 : o193 = oddZ 513 193 := by decide +kernel
private def o194 : ℕ := eval% oddZ 513 194
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho194 : o194 = oddZ 513 194 := by decide +kernel
private def o197 : ℕ := eval% oddZ 513 197
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho197 : o197 = oddZ 513 197 := by decide +kernel
private def o198 : ℕ := eval% oddZ 513 198
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho198 : o198 = oddZ 513 198 := by decide +kernel
private def o201 : ℕ := eval% oddZ 513 201
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho201 : o201 = oddZ 513 201 := by decide +kernel
private def o202 : ℕ := eval% oddZ 513 202
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho202 : o202 = oddZ 513 202 := by decide +kernel
private def o205 : ℕ := eval% oddZ 513 205
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho205 : o205 = oddZ 513 205 := by decide +kernel
private def o206 : ℕ := eval% oddZ 2049 206
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho206 : o206 = oddZ 2049 206 := by decide +kernel
private def o209 : ℕ := eval% oddZ 513 209
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho209 : o209 = oddZ 513 209 := by decide +kernel
private def o210 : ℕ := eval% oddZ 513 210
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho210 : o210 = oddZ 513 210 := by decide +kernel
private def o213 : ℕ := eval% oddZ 513 213
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho213 : o213 = oddZ 513 213 := by decide +kernel
private def o214 : ℕ := eval% oddZ 513 214
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho214 : o214 = oddZ 513 214 := by decide +kernel
private def o217 : ℕ := eval% oddZ 513 217
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho217 : o217 = oddZ 513 217 := by decide +kernel
private def o218 : ℕ := eval% oddZ 513 218
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho218 : o218 = oddZ 513 218 := by decide +kernel
private def o221 : ℕ := eval% oddZ 513 221
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho221 : o221 = oddZ 513 221 := by decide +kernel
private def o222 : ℕ := eval% oddZ 2049 222
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho222 : o222 = oddZ 2049 222 := by decide +kernel
private def o225 : ℕ := eval% oddZ 513 225
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho225 : o225 = oddZ 513 225 := by decide +kernel
private def o226 : ℕ := eval% oddZ 513 226
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho226 : o226 = oddZ 513 226 := by decide +kernel
private def o229 : ℕ := eval% oddZ 513 229
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho229 : o229 = oddZ 513 229 := by decide +kernel
private def o230 : ℕ := eval% oddZ 513 230
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho230 : o230 = oddZ 513 230 := by decide +kernel
private def o233 : ℕ := eval% oddZ 513 233
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho233 : o233 = oddZ 513 233 := by decide +kernel
private def o234 : ℕ := eval% oddZ 513 234
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho234 : o234 = oddZ 513 234 := by decide +kernel
private def o237 : ℕ := eval% oddZ 513 237
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho237 : o237 = oddZ 513 237 := by decide +kernel
private def o238 : ℕ := eval% oddZ 2049 238
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho238 : o238 = oddZ 2049 238 := by decide +kernel
private def o241 : ℕ := eval% oddZ 513 241
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho241 : o241 = oddZ 513 241 := by decide +kernel
private def o242 : ℕ := eval% oddZ 513 242
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho242 : o242 = oddZ 513 242 := by decide +kernel
private def o245 : ℕ := eval% oddZ 513 245
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho245 : o245 = oddZ 513 245 := by decide +kernel
private def o246 : ℕ := eval% oddZ 513 246
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho246 : o246 = oddZ 513 246 := by decide +kernel
private def o249 : ℕ := eval% oddZ 513 249
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho249 : o249 = oddZ 513 249 := by decide +kernel
private def o250 : ℕ := eval% oddZ 513 250
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho250 : o250 = oddZ 513 250 := by decide +kernel
private def o253 : ℕ := eval% oddZ 513 253
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho253 : o253 = oddZ 513 253 := by decide +kernel
private def o254 : ℕ := eval% oddZ 2049 254
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ho254 : o254 = oddZ 2049 254 := by decide +kernel
private def oTable (r : ℕ) : {b : ℕ // ∀ j, b.testBit j=true → OddBinary (modulus*j+r)} :=
  match r with
  | 1 => oddChecked 1 513 o1 (by decide) ho1
  | 2 => oddChecked 2 513 o2 (by decide) ho2
  | 5 => oddChecked 5 513 o5 (by decide) ho5
  | 6 => oddChecked 6 513 o6 (by decide) ho6
  | 9 => oddChecked 9 513 o9 (by decide) ho9
  | 10 => oddChecked 10 513 o10 (by decide) ho10
  | 13 => oddChecked 13 513 o13 (by decide) ho13
  | 14 => oddChecked 14 2049 o14 (by decide) ho14
  | 17 => oddChecked 17 513 o17 (by decide) ho17
  | 18 => oddChecked 18 513 o18 (by decide) ho18
  | 21 => oddChecked 21 513 o21 (by decide) ho21
  | 22 => oddChecked 22 513 o22 (by decide) ho22
  | 25 => oddChecked 25 513 o25 (by decide) ho25
  | 26 => oddChecked 26 513 o26 (by decide) ho26
  | 29 => oddChecked 29 513 o29 (by decide) ho29
  | 30 => oddChecked 30 2049 o30 (by decide) ho30
  | 33 => oddChecked 33 513 o33 (by decide) ho33
  | 34 => oddChecked 34 513 o34 (by decide) ho34
  | 37 => oddChecked 37 513 o37 (by decide) ho37
  | 38 => oddChecked 38 513 o38 (by decide) ho38
  | 41 => oddChecked 41 513 o41 (by decide) ho41
  | 42 => oddChecked 42 513 o42 (by decide) ho42
  | 45 => oddChecked 45 513 o45 (by decide) ho45
  | 46 => oddChecked 46 2049 o46 (by decide) ho46
  | 49 => oddChecked 49 513 o49 (by decide) ho49
  | 50 => oddChecked 50 513 o50 (by decide) ho50
  | 53 => oddChecked 53 513 o53 (by decide) ho53
  | 54 => oddChecked 54 513 o54 (by decide) ho54
  | 57 => oddChecked 57 513 o57 (by decide) ho57
  | 58 => oddChecked 58 513 o58 (by decide) ho58
  | 61 => oddChecked 61 513 o61 (by decide) ho61
  | 62 => oddChecked 62 2049 o62 (by decide) ho62
  | 65 => oddChecked 65 513 o65 (by decide) ho65
  | 66 => oddChecked 66 513 o66 (by decide) ho66
  | 69 => oddChecked 69 513 o69 (by decide) ho69
  | 70 => oddChecked 70 513 o70 (by decide) ho70
  | 73 => oddChecked 73 513 o73 (by decide) ho73
  | 74 => oddChecked 74 513 o74 (by decide) ho74
  | 77 => oddChecked 77 513 o77 (by decide) ho77
  | 78 => oddChecked 78 2049 o78 (by decide) ho78
  | 81 => oddChecked 81 513 o81 (by decide) ho81
  | 82 => oddChecked 82 513 o82 (by decide) ho82
  | 85 => oddChecked 85 513 o85 (by decide) ho85
  | 86 => oddChecked 86 513 o86 (by decide) ho86
  | 89 => oddChecked 89 513 o89 (by decide) ho89
  | 90 => oddChecked 90 513 o90 (by decide) ho90
  | 93 => oddChecked 93 513 o93 (by decide) ho93
  | 94 => oddChecked 94 2049 o94 (by decide) ho94
  | 97 => oddChecked 97 513 o97 (by decide) ho97
  | 98 => oddChecked 98 513 o98 (by decide) ho98
  | 101 => oddChecked 101 513 o101 (by decide) ho101
  | 102 => oddChecked 102 513 o102 (by decide) ho102
  | 105 => oddChecked 105 513 o105 (by decide) ho105
  | 106 => oddChecked 106 513 o106 (by decide) ho106
  | 109 => oddChecked 109 513 o109 (by decide) ho109
  | 110 => oddChecked 110 2049 o110 (by decide) ho110
  | 113 => oddChecked 113 513 o113 (by decide) ho113
  | 114 => oddChecked 114 513 o114 (by decide) ho114
  | 117 => oddChecked 117 513 o117 (by decide) ho117
  | 118 => oddChecked 118 513 o118 (by decide) ho118
  | 121 => oddChecked 121 513 o121 (by decide) ho121
  | 122 => oddChecked 122 513 o122 (by decide) ho122
  | 125 => oddChecked 125 513 o125 (by decide) ho125
  | 126 => oddChecked 126 2049 o126 (by decide) ho126
  | 129 => oddChecked 129 513 o129 (by decide) ho129
  | 130 => oddChecked 130 513 o130 (by decide) ho130
  | 133 => oddChecked 133 513 o133 (by decide) ho133
  | 134 => oddChecked 134 513 o134 (by decide) ho134
  | 137 => oddChecked 137 513 o137 (by decide) ho137
  | 138 => oddChecked 138 513 o138 (by decide) ho138
  | 141 => oddChecked 141 513 o141 (by decide) ho141
  | 142 => oddChecked 142 2049 o142 (by decide) ho142
  | 145 => oddChecked 145 513 o145 (by decide) ho145
  | 146 => oddChecked 146 513 o146 (by decide) ho146
  | 149 => oddChecked 149 513 o149 (by decide) ho149
  | 150 => oddChecked 150 513 o150 (by decide) ho150
  | 153 => oddChecked 153 513 o153 (by decide) ho153
  | 154 => oddChecked 154 513 o154 (by decide) ho154
  | 157 => oddChecked 157 513 o157 (by decide) ho157
  | 158 => oddChecked 158 2049 o158 (by decide) ho158
  | 161 => oddChecked 161 513 o161 (by decide) ho161
  | 162 => oddChecked 162 513 o162 (by decide) ho162
  | 165 => oddChecked 165 513 o165 (by decide) ho165
  | 166 => oddChecked 166 513 o166 (by decide) ho166
  | 169 => oddChecked 169 513 o169 (by decide) ho169
  | 170 => oddChecked 170 513 o170 (by decide) ho170
  | 173 => oddChecked 173 513 o173 (by decide) ho173
  | 174 => oddChecked 174 2049 o174 (by decide) ho174
  | 177 => oddChecked 177 513 o177 (by decide) ho177
  | 178 => oddChecked 178 513 o178 (by decide) ho178
  | 181 => oddChecked 181 513 o181 (by decide) ho181
  | 182 => oddChecked 182 513 o182 (by decide) ho182
  | 185 => oddChecked 185 513 o185 (by decide) ho185
  | 186 => oddChecked 186 513 o186 (by decide) ho186
  | 189 => oddChecked 189 513 o189 (by decide) ho189
  | 190 => oddChecked 190 2049 o190 (by decide) ho190
  | 193 => oddChecked 193 513 o193 (by decide) ho193
  | 194 => oddChecked 194 513 o194 (by decide) ho194
  | 197 => oddChecked 197 513 o197 (by decide) ho197
  | 198 => oddChecked 198 513 o198 (by decide) ho198
  | 201 => oddChecked 201 513 o201 (by decide) ho201
  | 202 => oddChecked 202 513 o202 (by decide) ho202
  | 205 => oddChecked 205 513 o205 (by decide) ho205
  | 206 => oddChecked 206 2049 o206 (by decide) ho206
  | 209 => oddChecked 209 513 o209 (by decide) ho209
  | 210 => oddChecked 210 513 o210 (by decide) ho210
  | 213 => oddChecked 213 513 o213 (by decide) ho213
  | 214 => oddChecked 214 513 o214 (by decide) ho214
  | 217 => oddChecked 217 513 o217 (by decide) ho217
  | 218 => oddChecked 218 513 o218 (by decide) ho218
  | 221 => oddChecked 221 513 o221 (by decide) ho221
  | 222 => oddChecked 222 2049 o222 (by decide) ho222
  | 225 => oddChecked 225 513 o225 (by decide) ho225
  | 226 => oddChecked 226 513 o226 (by decide) ho226
  | 229 => oddChecked 229 513 o229 (by decide) ho229
  | 230 => oddChecked 230 513 o230 (by decide) ho230
  | 233 => oddChecked 233 513 o233 (by decide) ho233
  | 234 => oddChecked 234 513 o234 (by decide) ho234
  | 237 => oddChecked 237 513 o237 (by decide) ho237
  | 238 => oddChecked 238 2049 o238 (by decide) ho238
  | 241 => oddChecked 241 513 o241 (by decide) ho241
  | 242 => oddChecked 242 513 o242 (by decide) ho242
  | 245 => oddChecked 245 513 o245 (by decide) ho245
  | 246 => oddChecked 246 513 o246 (by decide) ho246
  | 249 => oddChecked 249 513 o249 (by decide) ho249
  | 250 => oddChecked 250 513 o250 (by decide) ho250
  | 253 => oddChecked 253 513 o253 (by decide) ho253
  | 254 => oddChecked 254 2049 o254 (by decide) ho254
  | _ => ⟨0,by simp⟩
private def e0 : ℕ := eval% evenZ 2049 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he0 : e0 = evenZ 2049 0 := by decide +kernel
private def e1 : ℕ := eval% evenZ 513 1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he1 : e1 = evenZ 513 1 := by decide +kernel
private def e2 : ℕ := eval% evenZ 513 2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he2 : e2 = evenZ 513 2 := by decide +kernel
private def e3 : ℕ := eval% evenZ 513 3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he3 : e3 = evenZ 513 3 := by decide +kernel
private def e4 : ℕ := eval% evenZ 513 4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he4 : e4 = evenZ 513 4 := by decide +kernel
private def e6 : ℕ := eval% evenZ 2049 6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he6 : e6 = evenZ 2049 6 := by decide +kernel
private def e8 : ℕ := eval% evenZ 2049 8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he8 : e8 = evenZ 2049 8 := by decide +kernel
private def e9 : ℕ := eval% evenZ 513 9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he9 : e9 = evenZ 513 9 := by decide +kernel
private def e11 : ℕ := eval% evenZ 513 11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he11 : e11 = evenZ 513 11 := by decide +kernel
private def e12 : ℕ := eval% evenZ 2049 12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he12 : e12 = evenZ 2049 12 := by decide +kernel
private def e16 : ℕ := eval% evenZ 2049 16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he16 : e16 = evenZ 2049 16 := by decide +kernel
private def e17 : ℕ := eval% evenZ 513 17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he17 : e17 = evenZ 513 17 := by decide +kernel
private def e18 : ℕ := eval% evenZ 513 18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he18 : e18 = evenZ 513 18 := by decide +kernel
private def e19 : ℕ := eval% evenZ 513 19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he19 : e19 = evenZ 513 19 := by decide +kernel
private def e20 : ℕ := eval% evenZ 513 20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he20 : e20 = evenZ 513 20 := by decide +kernel
private def e22 : ℕ := eval% evenZ 2049 22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he22 : e22 = evenZ 2049 22 := by decide +kernel
private def e24 : ℕ := eval% evenZ 2049 24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he24 : e24 = evenZ 2049 24 := by decide +kernel
private def e25 : ℕ := eval% evenZ 513 25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he25 : e25 = evenZ 513 25 := by decide +kernel
private def e27 : ℕ := eval% evenZ 513 27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he27 : e27 = evenZ 513 27 := by decide +kernel
private def e28 : ℕ := eval% evenZ 2049 28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he28 : e28 = evenZ 2049 28 := by decide +kernel
private def e32 : ℕ := eval% evenZ 2049 32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he32 : e32 = evenZ 2049 32 := by decide +kernel
private def e33 : ℕ := eval% evenZ 513 33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he33 : e33 = evenZ 513 33 := by decide +kernel
private def e34 : ℕ := eval% evenZ 513 34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he34 : e34 = evenZ 513 34 := by decide +kernel
private def e35 : ℕ := eval% evenZ 513 35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he35 : e35 = evenZ 513 35 := by decide +kernel
private def e36 : ℕ := eval% evenZ 513 36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he36 : e36 = evenZ 513 36 := by decide +kernel
private def e38 : ℕ := eval% evenZ 2049 38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he38 : e38 = evenZ 2049 38 := by decide +kernel
private def e40 : ℕ := eval% evenZ 2049 40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he40 : e40 = evenZ 2049 40 := by decide +kernel
private def e41 : ℕ := eval% evenZ 513 41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he41 : e41 = evenZ 513 41 := by decide +kernel
private def e43 : ℕ := eval% evenZ 513 43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he43 : e43 = evenZ 513 43 := by decide +kernel
private def e44 : ℕ := eval% evenZ 2049 44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he44 : e44 = evenZ 2049 44 := by decide +kernel
private def e48 : ℕ := eval% evenZ 2049 48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he48 : e48 = evenZ 2049 48 := by decide +kernel
private def e49 : ℕ := eval% evenZ 513 49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he49 : e49 = evenZ 513 49 := by decide +kernel
private def e50 : ℕ := eval% evenZ 513 50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he50 : e50 = evenZ 513 50 := by decide +kernel
private def e51 : ℕ := eval% evenZ 513 51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he51 : e51 = evenZ 513 51 := by decide +kernel
private def e52 : ℕ := eval% evenZ 513 52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he52 : e52 = evenZ 513 52 := by decide +kernel
private def e54 : ℕ := eval% evenZ 2049 54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he54 : e54 = evenZ 2049 54 := by decide +kernel
private def e56 : ℕ := eval% evenZ 2049 56
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he56 : e56 = evenZ 2049 56 := by decide +kernel
private def e57 : ℕ := eval% evenZ 513 57
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he57 : e57 = evenZ 513 57 := by decide +kernel
private def e59 : ℕ := eval% evenZ 513 59
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he59 : e59 = evenZ 513 59 := by decide +kernel
private def e60 : ℕ := eval% evenZ 2049 60
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he60 : e60 = evenZ 2049 60 := by decide +kernel
private def e64 : ℕ := eval% evenZ 2049 64
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he64 : e64 = evenZ 2049 64 := by decide +kernel
private def e65 : ℕ := eval% evenZ 513 65
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he65 : e65 = evenZ 513 65 := by decide +kernel
private def e66 : ℕ := eval% evenZ 513 66
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he66 : e66 = evenZ 513 66 := by decide +kernel
private def e67 : ℕ := eval% evenZ 513 67
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he67 : e67 = evenZ 513 67 := by decide +kernel
private def e68 : ℕ := eval% evenZ 513 68
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he68 : e68 = evenZ 513 68 := by decide +kernel
private def e70 : ℕ := eval% evenZ 2049 70
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he70 : e70 = evenZ 2049 70 := by decide +kernel
private def e72 : ℕ := eval% evenZ 2049 72
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he72 : e72 = evenZ 2049 72 := by decide +kernel
private def e73 : ℕ := eval% evenZ 513 73
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he73 : e73 = evenZ 513 73 := by decide +kernel
private def e75 : ℕ := eval% evenZ 513 75
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he75 : e75 = evenZ 513 75 := by decide +kernel
private def e76 : ℕ := eval% evenZ 2049 76
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he76 : e76 = evenZ 2049 76 := by decide +kernel
private def e80 : ℕ := eval% evenZ 2049 80
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he80 : e80 = evenZ 2049 80 := by decide +kernel
private def e81 : ℕ := eval% evenZ 513 81
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he81 : e81 = evenZ 513 81 := by decide +kernel
private def e82 : ℕ := eval% evenZ 513 82
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he82 : e82 = evenZ 513 82 := by decide +kernel
private def e83 : ℕ := eval% evenZ 513 83
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he83 : e83 = evenZ 513 83 := by decide +kernel
private def e84 : ℕ := eval% evenZ 513 84
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he84 : e84 = evenZ 513 84 := by decide +kernel
private def e86 : ℕ := eval% evenZ 2049 86
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he86 : e86 = evenZ 2049 86 := by decide +kernel
private def e88 : ℕ := eval% evenZ 2049 88
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he88 : e88 = evenZ 2049 88 := by decide +kernel
private def e89 : ℕ := eval% evenZ 513 89
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he89 : e89 = evenZ 513 89 := by decide +kernel
private def e91 : ℕ := eval% evenZ 513 91
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he91 : e91 = evenZ 513 91 := by decide +kernel
private def e92 : ℕ := eval% evenZ 2049 92
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he92 : e92 = evenZ 2049 92 := by decide +kernel
private def e96 : ℕ := eval% evenZ 2049 96
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he96 : e96 = evenZ 2049 96 := by decide +kernel
private def e97 : ℕ := eval% evenZ 513 97
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he97 : e97 = evenZ 513 97 := by decide +kernel
private def e98 : ℕ := eval% evenZ 513 98
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he98 : e98 = evenZ 513 98 := by decide +kernel
private def e99 : ℕ := eval% evenZ 513 99
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he99 : e99 = evenZ 513 99 := by decide +kernel
private def e100 : ℕ := eval% evenZ 513 100
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he100 : e100 = evenZ 513 100 := by decide +kernel
private def e102 : ℕ := eval% evenZ 2049 102
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he102 : e102 = evenZ 2049 102 := by decide +kernel
private def e104 : ℕ := eval% evenZ 2049 104
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he104 : e104 = evenZ 2049 104 := by decide +kernel
private def e105 : ℕ := eval% evenZ 513 105
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he105 : e105 = evenZ 513 105 := by decide +kernel
private def e107 : ℕ := eval% evenZ 513 107
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he107 : e107 = evenZ 513 107 := by decide +kernel
private def e108 : ℕ := eval% evenZ 2049 108
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he108 : e108 = evenZ 2049 108 := by decide +kernel
private def e112 : ℕ := eval% evenZ 2049 112
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he112 : e112 = evenZ 2049 112 := by decide +kernel
private def e113 : ℕ := eval% evenZ 513 113
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he113 : e113 = evenZ 513 113 := by decide +kernel
private def e114 : ℕ := eval% evenZ 513 114
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he114 : e114 = evenZ 513 114 := by decide +kernel
private def e115 : ℕ := eval% evenZ 513 115
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he115 : e115 = evenZ 513 115 := by decide +kernel
private def e116 : ℕ := eval% evenZ 513 116
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he116 : e116 = evenZ 513 116 := by decide +kernel
private def e118 : ℕ := eval% evenZ 2049 118
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he118 : e118 = evenZ 2049 118 := by decide +kernel
private def e120 : ℕ := eval% evenZ 2049 120
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he120 : e120 = evenZ 2049 120 := by decide +kernel
private def e121 : ℕ := eval% evenZ 513 121
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he121 : e121 = evenZ 513 121 := by decide +kernel
private def e123 : ℕ := eval% evenZ 513 123
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he123 : e123 = evenZ 513 123 := by decide +kernel
private def e124 : ℕ := eval% evenZ 2049 124
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he124 : e124 = evenZ 2049 124 := by decide +kernel
private def e128 : ℕ := eval% evenZ 2049 128
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he128 : e128 = evenZ 2049 128 := by decide +kernel
private def e129 : ℕ := eval% evenZ 513 129
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he129 : e129 = evenZ 513 129 := by decide +kernel
private def e130 : ℕ := eval% evenZ 513 130
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he130 : e130 = evenZ 513 130 := by decide +kernel
private def e131 : ℕ := eval% evenZ 513 131
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he131 : e131 = evenZ 513 131 := by decide +kernel
private def e132 : ℕ := eval% evenZ 513 132
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he132 : e132 = evenZ 513 132 := by decide +kernel
private def e134 : ℕ := eval% evenZ 2049 134
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he134 : e134 = evenZ 2049 134 := by decide +kernel
private def e136 : ℕ := eval% evenZ 2049 136
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he136 : e136 = evenZ 2049 136 := by decide +kernel
private def e137 : ℕ := eval% evenZ 513 137
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he137 : e137 = evenZ 513 137 := by decide +kernel
private def e139 : ℕ := eval% evenZ 513 139
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he139 : e139 = evenZ 513 139 := by decide +kernel
private def e140 : ℕ := eval% evenZ 2049 140
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he140 : e140 = evenZ 2049 140 := by decide +kernel
private def e144 : ℕ := eval% evenZ 2049 144
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he144 : e144 = evenZ 2049 144 := by decide +kernel
private def e145 : ℕ := eval% evenZ 513 145
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he145 : e145 = evenZ 513 145 := by decide +kernel
private def e146 : ℕ := eval% evenZ 513 146
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he146 : e146 = evenZ 513 146 := by decide +kernel
private def e147 : ℕ := eval% evenZ 513 147
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he147 : e147 = evenZ 513 147 := by decide +kernel
private def e148 : ℕ := eval% evenZ 513 148
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he148 : e148 = evenZ 513 148 := by decide +kernel
private def e150 : ℕ := eval% evenZ 2049 150
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he150 : e150 = evenZ 2049 150 := by decide +kernel
private def e152 : ℕ := eval% evenZ 2049 152
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he152 : e152 = evenZ 2049 152 := by decide +kernel
private def e153 : ℕ := eval% evenZ 513 153
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he153 : e153 = evenZ 513 153 := by decide +kernel
private def e155 : ℕ := eval% evenZ 513 155
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he155 : e155 = evenZ 513 155 := by decide +kernel
private def e156 : ℕ := eval% evenZ 2049 156
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he156 : e156 = evenZ 2049 156 := by decide +kernel
private def e160 : ℕ := eval% evenZ 2049 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he160 : e160 = evenZ 2049 160 := by decide +kernel
private def e161 : ℕ := eval% evenZ 513 161
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he161 : e161 = evenZ 513 161 := by decide +kernel
private def e162 : ℕ := eval% evenZ 513 162
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he162 : e162 = evenZ 513 162 := by decide +kernel
private def e163 : ℕ := eval% evenZ 513 163
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he163 : e163 = evenZ 513 163 := by decide +kernel
private def e164 : ℕ := eval% evenZ 513 164
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he164 : e164 = evenZ 513 164 := by decide +kernel
private def e166 : ℕ := eval% evenZ 2049 166
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he166 : e166 = evenZ 2049 166 := by decide +kernel
private def e168 : ℕ := eval% evenZ 2049 168
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he168 : e168 = evenZ 2049 168 := by decide +kernel
private def e169 : ℕ := eval% evenZ 513 169
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he169 : e169 = evenZ 513 169 := by decide +kernel
private def e171 : ℕ := eval% evenZ 513 171
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he171 : e171 = evenZ 513 171 := by decide +kernel
private def e172 : ℕ := eval% evenZ 2049 172
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he172 : e172 = evenZ 2049 172 := by decide +kernel
private def e176 : ℕ := eval% evenZ 2049 176
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he176 : e176 = evenZ 2049 176 := by decide +kernel
private def e177 : ℕ := eval% evenZ 513 177
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he177 : e177 = evenZ 513 177 := by decide +kernel
private def e178 : ℕ := eval% evenZ 513 178
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he178 : e178 = evenZ 513 178 := by decide +kernel
private def e179 : ℕ := eval% evenZ 513 179
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he179 : e179 = evenZ 513 179 := by decide +kernel
private def e180 : ℕ := eval% evenZ 513 180
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he180 : e180 = evenZ 513 180 := by decide +kernel
private def e182 : ℕ := eval% evenZ 2049 182
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he182 : e182 = evenZ 2049 182 := by decide +kernel
private def e184 : ℕ := eval% evenZ 2049 184
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he184 : e184 = evenZ 2049 184 := by decide +kernel
private def e185 : ℕ := eval% evenZ 513 185
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he185 : e185 = evenZ 513 185 := by decide +kernel
private def e187 : ℕ := eval% evenZ 513 187
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he187 : e187 = evenZ 513 187 := by decide +kernel
private def e188 : ℕ := eval% evenZ 2049 188
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he188 : e188 = evenZ 2049 188 := by decide +kernel
private def e192 : ℕ := eval% evenZ 2049 192
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he192 : e192 = evenZ 2049 192 := by decide +kernel
private def e193 : ℕ := eval% evenZ 513 193
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he193 : e193 = evenZ 513 193 := by decide +kernel
private def e194 : ℕ := eval% evenZ 513 194
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he194 : e194 = evenZ 513 194 := by decide +kernel
private def e195 : ℕ := eval% evenZ 513 195
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he195 : e195 = evenZ 513 195 := by decide +kernel
private def e196 : ℕ := eval% evenZ 513 196
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he196 : e196 = evenZ 513 196 := by decide +kernel
private def e198 : ℕ := eval% evenZ 2049 198
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he198 : e198 = evenZ 2049 198 := by decide +kernel
private def e200 : ℕ := eval% evenZ 2049 200
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he200 : e200 = evenZ 2049 200 := by decide +kernel
private def e201 : ℕ := eval% evenZ 513 201
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he201 : e201 = evenZ 513 201 := by decide +kernel
private def e203 : ℕ := eval% evenZ 513 203
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he203 : e203 = evenZ 513 203 := by decide +kernel
private def e204 : ℕ := eval% evenZ 2049 204
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he204 : e204 = evenZ 2049 204 := by decide +kernel
private def e208 : ℕ := eval% evenZ 2049 208
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he208 : e208 = evenZ 2049 208 := by decide +kernel
private def e209 : ℕ := eval% evenZ 513 209
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he209 : e209 = evenZ 513 209 := by decide +kernel
private def e210 : ℕ := eval% evenZ 513 210
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he210 : e210 = evenZ 513 210 := by decide +kernel
private def e211 : ℕ := eval% evenZ 513 211
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he211 : e211 = evenZ 513 211 := by decide +kernel
private def e212 : ℕ := eval% evenZ 513 212
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he212 : e212 = evenZ 513 212 := by decide +kernel
private def e214 : ℕ := eval% evenZ 2049 214
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he214 : e214 = evenZ 2049 214 := by decide +kernel
private def e216 : ℕ := eval% evenZ 2049 216
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he216 : e216 = evenZ 2049 216 := by decide +kernel
private def e217 : ℕ := eval% evenZ 513 217
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he217 : e217 = evenZ 513 217 := by decide +kernel
private def e219 : ℕ := eval% evenZ 513 219
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he219 : e219 = evenZ 513 219 := by decide +kernel
private def e220 : ℕ := eval% evenZ 2049 220
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he220 : e220 = evenZ 2049 220 := by decide +kernel
private def e224 : ℕ := eval% evenZ 2049 224
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he224 : e224 = evenZ 2049 224 := by decide +kernel
private def e225 : ℕ := eval% evenZ 513 225
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he225 : e225 = evenZ 513 225 := by decide +kernel
private def e226 : ℕ := eval% evenZ 513 226
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he226 : e226 = evenZ 513 226 := by decide +kernel
private def e227 : ℕ := eval% evenZ 513 227
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he227 : e227 = evenZ 513 227 := by decide +kernel
private def e228 : ℕ := eval% evenZ 513 228
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he228 : e228 = evenZ 513 228 := by decide +kernel
private def e230 : ℕ := eval% evenZ 2049 230
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he230 : e230 = evenZ 2049 230 := by decide +kernel
private def e232 : ℕ := eval% evenZ 2049 232
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he232 : e232 = evenZ 2049 232 := by decide +kernel
private def e233 : ℕ := eval% evenZ 513 233
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he233 : e233 = evenZ 513 233 := by decide +kernel
private def e235 : ℕ := eval% evenZ 513 235
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he235 : e235 = evenZ 513 235 := by decide +kernel
private def e236 : ℕ := eval% evenZ 2049 236
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he236 : e236 = evenZ 2049 236 := by decide +kernel
private def e240 : ℕ := eval% evenZ 2049 240
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he240 : e240 = evenZ 2049 240 := by decide +kernel
private def e241 : ℕ := eval% evenZ 513 241
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he241 : e241 = evenZ 513 241 := by decide +kernel
private def e242 : ℕ := eval% evenZ 513 242
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he242 : e242 = evenZ 513 242 := by decide +kernel
private def e243 : ℕ := eval% evenZ 513 243
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he243 : e243 = evenZ 513 243 := by decide +kernel
private def e244 : ℕ := eval% evenZ 513 244
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he244 : e244 = evenZ 513 244 := by decide +kernel
private def e246 : ℕ := eval% evenZ 2049 246
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he246 : e246 = evenZ 2049 246 := by decide +kernel
private def e248 : ℕ := eval% evenZ 2049 248
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he248 : e248 = evenZ 2049 248 := by decide +kernel
private def e249 : ℕ := eval% evenZ 513 249
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he249 : e249 = evenZ 513 249 := by decide +kernel
private def e251 : ℕ := eval% evenZ 513 251
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he251 : e251 = evenZ 513 251 := by decide +kernel
private def e252 : ℕ := eval% evenZ 2049 252
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem he252 : e252 = evenZ 2049 252 := by decide +kernel
private def eTable (r : ℕ) : {b : ℕ // ∀ j, b.testBit j=true → Binary (modulus*j+r)} :=
  match r with
  | 0 => evenChecked 0 2049 e0 (by decide) he0
  | 1 => evenChecked 1 513 e1 (by decide) he1
  | 2 => evenChecked 2 513 e2 (by decide) he2
  | 3 => evenChecked 3 513 e3 (by decide) he3
  | 4 => evenChecked 4 513 e4 (by decide) he4
  | 6 => evenChecked 6 2049 e6 (by decide) he6
  | 8 => evenChecked 8 2049 e8 (by decide) he8
  | 9 => evenChecked 9 513 e9 (by decide) he9
  | 11 => evenChecked 11 513 e11 (by decide) he11
  | 12 => evenChecked 12 2049 e12 (by decide) he12
  | 16 => evenChecked 16 2049 e16 (by decide) he16
  | 17 => evenChecked 17 513 e17 (by decide) he17
  | 18 => evenChecked 18 513 e18 (by decide) he18
  | 19 => evenChecked 19 513 e19 (by decide) he19
  | 20 => evenChecked 20 513 e20 (by decide) he20
  | 22 => evenChecked 22 2049 e22 (by decide) he22
  | 24 => evenChecked 24 2049 e24 (by decide) he24
  | 25 => evenChecked 25 513 e25 (by decide) he25
  | 27 => evenChecked 27 513 e27 (by decide) he27
  | 28 => evenChecked 28 2049 e28 (by decide) he28
  | 32 => evenChecked 32 2049 e32 (by decide) he32
  | 33 => evenChecked 33 513 e33 (by decide) he33
  | 34 => evenChecked 34 513 e34 (by decide) he34
  | 35 => evenChecked 35 513 e35 (by decide) he35
  | 36 => evenChecked 36 513 e36 (by decide) he36
  | 38 => evenChecked 38 2049 e38 (by decide) he38
  | 40 => evenChecked 40 2049 e40 (by decide) he40
  | 41 => evenChecked 41 513 e41 (by decide) he41
  | 43 => evenChecked 43 513 e43 (by decide) he43
  | 44 => evenChecked 44 2049 e44 (by decide) he44
  | 48 => evenChecked 48 2049 e48 (by decide) he48
  | 49 => evenChecked 49 513 e49 (by decide) he49
  | 50 => evenChecked 50 513 e50 (by decide) he50
  | 51 => evenChecked 51 513 e51 (by decide) he51
  | 52 => evenChecked 52 513 e52 (by decide) he52
  | 54 => evenChecked 54 2049 e54 (by decide) he54
  | 56 => evenChecked 56 2049 e56 (by decide) he56
  | 57 => evenChecked 57 513 e57 (by decide) he57
  | 59 => evenChecked 59 513 e59 (by decide) he59
  | 60 => evenChecked 60 2049 e60 (by decide) he60
  | 64 => evenChecked 64 2049 e64 (by decide) he64
  | 65 => evenChecked 65 513 e65 (by decide) he65
  | 66 => evenChecked 66 513 e66 (by decide) he66
  | 67 => evenChecked 67 513 e67 (by decide) he67
  | 68 => evenChecked 68 513 e68 (by decide) he68
  | 70 => evenChecked 70 2049 e70 (by decide) he70
  | 72 => evenChecked 72 2049 e72 (by decide) he72
  | 73 => evenChecked 73 513 e73 (by decide) he73
  | 75 => evenChecked 75 513 e75 (by decide) he75
  | 76 => evenChecked 76 2049 e76 (by decide) he76
  | 80 => evenChecked 80 2049 e80 (by decide) he80
  | 81 => evenChecked 81 513 e81 (by decide) he81
  | 82 => evenChecked 82 513 e82 (by decide) he82
  | 83 => evenChecked 83 513 e83 (by decide) he83
  | 84 => evenChecked 84 513 e84 (by decide) he84
  | 86 => evenChecked 86 2049 e86 (by decide) he86
  | 88 => evenChecked 88 2049 e88 (by decide) he88
  | 89 => evenChecked 89 513 e89 (by decide) he89
  | 91 => evenChecked 91 513 e91 (by decide) he91
  | 92 => evenChecked 92 2049 e92 (by decide) he92
  | 96 => evenChecked 96 2049 e96 (by decide) he96
  | 97 => evenChecked 97 513 e97 (by decide) he97
  | 98 => evenChecked 98 513 e98 (by decide) he98
  | 99 => evenChecked 99 513 e99 (by decide) he99
  | 100 => evenChecked 100 513 e100 (by decide) he100
  | 102 => evenChecked 102 2049 e102 (by decide) he102
  | 104 => evenChecked 104 2049 e104 (by decide) he104
  | 105 => evenChecked 105 513 e105 (by decide) he105
  | 107 => evenChecked 107 513 e107 (by decide) he107
  | 108 => evenChecked 108 2049 e108 (by decide) he108
  | 112 => evenChecked 112 2049 e112 (by decide) he112
  | 113 => evenChecked 113 513 e113 (by decide) he113
  | 114 => evenChecked 114 513 e114 (by decide) he114
  | 115 => evenChecked 115 513 e115 (by decide) he115
  | 116 => evenChecked 116 513 e116 (by decide) he116
  | 118 => evenChecked 118 2049 e118 (by decide) he118
  | 120 => evenChecked 120 2049 e120 (by decide) he120
  | 121 => evenChecked 121 513 e121 (by decide) he121
  | 123 => evenChecked 123 513 e123 (by decide) he123
  | 124 => evenChecked 124 2049 e124 (by decide) he124
  | 128 => evenChecked 128 2049 e128 (by decide) he128
  | 129 => evenChecked 129 513 e129 (by decide) he129
  | 130 => evenChecked 130 513 e130 (by decide) he130
  | 131 => evenChecked 131 513 e131 (by decide) he131
  | 132 => evenChecked 132 513 e132 (by decide) he132
  | 134 => evenChecked 134 2049 e134 (by decide) he134
  | 136 => evenChecked 136 2049 e136 (by decide) he136
  | 137 => evenChecked 137 513 e137 (by decide) he137
  | 139 => evenChecked 139 513 e139 (by decide) he139
  | 140 => evenChecked 140 2049 e140 (by decide) he140
  | 144 => evenChecked 144 2049 e144 (by decide) he144
  | 145 => evenChecked 145 513 e145 (by decide) he145
  | 146 => evenChecked 146 513 e146 (by decide) he146
  | 147 => evenChecked 147 513 e147 (by decide) he147
  | 148 => evenChecked 148 513 e148 (by decide) he148
  | 150 => evenChecked 150 2049 e150 (by decide) he150
  | 152 => evenChecked 152 2049 e152 (by decide) he152
  | 153 => evenChecked 153 513 e153 (by decide) he153
  | 155 => evenChecked 155 513 e155 (by decide) he155
  | 156 => evenChecked 156 2049 e156 (by decide) he156
  | 160 => evenChecked 160 2049 e160 (by decide) he160
  | 161 => evenChecked 161 513 e161 (by decide) he161
  | 162 => evenChecked 162 513 e162 (by decide) he162
  | 163 => evenChecked 163 513 e163 (by decide) he163
  | 164 => evenChecked 164 513 e164 (by decide) he164
  | 166 => evenChecked 166 2049 e166 (by decide) he166
  | 168 => evenChecked 168 2049 e168 (by decide) he168
  | 169 => evenChecked 169 513 e169 (by decide) he169
  | 171 => evenChecked 171 513 e171 (by decide) he171
  | 172 => evenChecked 172 2049 e172 (by decide) he172
  | 176 => evenChecked 176 2049 e176 (by decide) he176
  | 177 => evenChecked 177 513 e177 (by decide) he177
  | 178 => evenChecked 178 513 e178 (by decide) he178
  | 179 => evenChecked 179 513 e179 (by decide) he179
  | 180 => evenChecked 180 513 e180 (by decide) he180
  | 182 => evenChecked 182 2049 e182 (by decide) he182
  | 184 => evenChecked 184 2049 e184 (by decide) he184
  | 185 => evenChecked 185 513 e185 (by decide) he185
  | 187 => evenChecked 187 513 e187 (by decide) he187
  | 188 => evenChecked 188 2049 e188 (by decide) he188
  | 192 => evenChecked 192 2049 e192 (by decide) he192
  | 193 => evenChecked 193 513 e193 (by decide) he193
  | 194 => evenChecked 194 513 e194 (by decide) he194
  | 195 => evenChecked 195 513 e195 (by decide) he195
  | 196 => evenChecked 196 513 e196 (by decide) he196
  | 198 => evenChecked 198 2049 e198 (by decide) he198
  | 200 => evenChecked 200 2049 e200 (by decide) he200
  | 201 => evenChecked 201 513 e201 (by decide) he201
  | 203 => evenChecked 203 513 e203 (by decide) he203
  | 204 => evenChecked 204 2049 e204 (by decide) he204
  | 208 => evenChecked 208 2049 e208 (by decide) he208
  | 209 => evenChecked 209 513 e209 (by decide) he209
  | 210 => evenChecked 210 513 e210 (by decide) he210
  | 211 => evenChecked 211 513 e211 (by decide) he211
  | 212 => evenChecked 212 513 e212 (by decide) he212
  | 214 => evenChecked 214 2049 e214 (by decide) he214
  | 216 => evenChecked 216 2049 e216 (by decide) he216
  | 217 => evenChecked 217 513 e217 (by decide) he217
  | 219 => evenChecked 219 513 e219 (by decide) he219
  | 220 => evenChecked 220 2049 e220 (by decide) he220
  | 224 => evenChecked 224 2049 e224 (by decide) he224
  | 225 => evenChecked 225 513 e225 (by decide) he225
  | 226 => evenChecked 226 513 e226 (by decide) he226
  | 227 => evenChecked 227 513 e227 (by decide) he227
  | 228 => evenChecked 228 513 e228 (by decide) he228
  | 230 => evenChecked 230 2049 e230 (by decide) he230
  | 232 => evenChecked 232 2049 e232 (by decide) he232
  | 233 => evenChecked 233 513 e233 (by decide) he233
  | 235 => evenChecked 235 513 e235 (by decide) he235
  | 236 => evenChecked 236 2049 e236 (by decide) he236
  | 240 => evenChecked 240 2049 e240 (by decide) he240
  | 241 => evenChecked 241 513 e241 (by decide) he241
  | 242 => evenChecked 242 513 e242 (by decide) he242
  | 243 => evenChecked 243 513 e243 (by decide) he243
  | 244 => evenChecked 244 513 e244 (by decide) he244
  | 246 => evenChecked 246 2049 e246 (by decide) he246
  | 248 => evenChecked 248 2049 e248 (by decide) he248
  | 249 => evenChecked 249 513 e249 (by decide) he249
  | 251 => evenChecked 251 513 e251 (by decide) he251
  | 252 => evenChecked 252 2049 e252 (by decide) he252
  | _ => ⟨0,by simp⟩

private def threeBits (r : ℕ) := compose (fun s => (oTable s).val) (fun s => (eTable s).val) r
private theorem threeBits_sound {r j : ℕ} (hr : r < modulus) (h : (threeBits r).testBit j=true) :
    Three (modulus*j+r) :=
  compose_sound _ _ (fun s j _ h => (oTable s).property j h)
    (fun s j _ h => (eTable s).property j h) hr h
private def threeChecked (r value : ℕ) (hr : r < modulus) (eq : value = threeBits r) :
    {b : ℕ // ∀ j, b.testBit j=true → Three (modulus*j+r)} :=
  ⟨value, fun j h => threeBits_sound hr (eq ▸ h)⟩
private def t0 : ℕ := eval% threeBits 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht0 : t0 = threeBits 0 := by decide +kernel
private def t1 : ℕ := eval% threeBits 1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht1 : t1 = threeBits 1 := by decide +kernel
private def t2 : ℕ := eval% threeBits 2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht2 : t2 = threeBits 2 := by decide +kernel
private def t3 : ℕ := eval% threeBits 3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht3 : t3 = threeBits 3 := by decide +kernel
private def t4 : ℕ := eval% threeBits 4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht4 : t4 = threeBits 4 := by decide +kernel
private def t5 : ℕ := eval% threeBits 5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht5 : t5 = threeBits 5 := by decide +kernel
private def t6 : ℕ := eval% threeBits 6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht6 : t6 = threeBits 6 := by decide +kernel
private def t7 : ℕ := eval% threeBits 7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht7 : t7 = threeBits 7 := by decide +kernel
private def t8 : ℕ := eval% threeBits 8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht8 : t8 = threeBits 8 := by decide +kernel
private def t9 : ℕ := eval% threeBits 9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht9 : t9 = threeBits 9 := by decide +kernel
private def t10 : ℕ := eval% threeBits 10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht10 : t10 = threeBits 10 := by decide +kernel
private def t11 : ℕ := eval% threeBits 11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht11 : t11 = threeBits 11 := by decide +kernel
private def t12 : ℕ := eval% threeBits 12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht12 : t12 = threeBits 12 := by decide +kernel
private def t13 : ℕ := eval% threeBits 13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht13 : t13 = threeBits 13 := by decide +kernel
private def t14 : ℕ := eval% threeBits 14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht14 : t14 = threeBits 14 := by decide +kernel
private def t15 : ℕ := eval% threeBits 15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht15 : t15 = threeBits 15 := by decide +kernel
private def t16 : ℕ := eval% threeBits 16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht16 : t16 = threeBits 16 := by decide +kernel
private def t17 : ℕ := eval% threeBits 17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht17 : t17 = threeBits 17 := by decide +kernel
private def t18 : ℕ := eval% threeBits 18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht18 : t18 = threeBits 18 := by decide +kernel
private def t19 : ℕ := eval% threeBits 19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht19 : t19 = threeBits 19 := by decide +kernel
private def t20 : ℕ := eval% threeBits 20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht20 : t20 = threeBits 20 := by decide +kernel
private def t21 : ℕ := eval% threeBits 21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht21 : t21 = threeBits 21 := by decide +kernel
private def t22 : ℕ := eval% threeBits 22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht22 : t22 = threeBits 22 := by decide +kernel
private def t23 : ℕ := eval% threeBits 23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht23 : t23 = threeBits 23 := by decide +kernel
private def t24 : ℕ := eval% threeBits 24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht24 : t24 = threeBits 24 := by decide +kernel
private def t25 : ℕ := eval% threeBits 25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht25 : t25 = threeBits 25 := by decide +kernel
private def t26 : ℕ := eval% threeBits 26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht26 : t26 = threeBits 26 := by decide +kernel
private def t27 : ℕ := eval% threeBits 27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht27 : t27 = threeBits 27 := by decide +kernel
private def t28 : ℕ := eval% threeBits 28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht28 : t28 = threeBits 28 := by decide +kernel
private def t29 : ℕ := eval% threeBits 29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht29 : t29 = threeBits 29 := by decide +kernel
private def t30 : ℕ := eval% threeBits 30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht30 : t30 = threeBits 30 := by decide +kernel
private def t31 : ℕ := eval% threeBits 31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht31 : t31 = threeBits 31 := by decide +kernel
private def t32 : ℕ := eval% threeBits 32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht32 : t32 = threeBits 32 := by decide +kernel
private def t33 : ℕ := eval% threeBits 33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht33 : t33 = threeBits 33 := by decide +kernel
private def t34 : ℕ := eval% threeBits 34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht34 : t34 = threeBits 34 := by decide +kernel
private def t35 : ℕ := eval% threeBits 35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht35 : t35 = threeBits 35 := by decide +kernel
private def t36 : ℕ := eval% threeBits 36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht36 : t36 = threeBits 36 := by decide +kernel
private def t37 : ℕ := eval% threeBits 37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht37 : t37 = threeBits 37 := by decide +kernel
private def t38 : ℕ := eval% threeBits 38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht38 : t38 = threeBits 38 := by decide +kernel
private def t39 : ℕ := eval% threeBits 39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht39 : t39 = threeBits 39 := by decide +kernel
private def t40 : ℕ := eval% threeBits 40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht40 : t40 = threeBits 40 := by decide +kernel
private def t41 : ℕ := eval% threeBits 41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht41 : t41 = threeBits 41 := by decide +kernel
private def t42 : ℕ := eval% threeBits 42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht42 : t42 = threeBits 42 := by decide +kernel
private def t43 : ℕ := eval% threeBits 43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht43 : t43 = threeBits 43 := by decide +kernel
private def t44 : ℕ := eval% threeBits 44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht44 : t44 = threeBits 44 := by decide +kernel
private def t45 : ℕ := eval% threeBits 45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht45 : t45 = threeBits 45 := by decide +kernel
private def t46 : ℕ := eval% threeBits 46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht46 : t46 = threeBits 46 := by decide +kernel
private def t47 : ℕ := eval% threeBits 47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht47 : t47 = threeBits 47 := by decide +kernel
private def t48 : ℕ := eval% threeBits 48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht48 : t48 = threeBits 48 := by decide +kernel
private def t49 : ℕ := eval% threeBits 49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht49 : t49 = threeBits 49 := by decide +kernel
private def t50 : ℕ := eval% threeBits 50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht50 : t50 = threeBits 50 := by decide +kernel
private def t51 : ℕ := eval% threeBits 51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht51 : t51 = threeBits 51 := by decide +kernel
private def t52 : ℕ := eval% threeBits 52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht52 : t52 = threeBits 52 := by decide +kernel
private def t53 : ℕ := eval% threeBits 53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht53 : t53 = threeBits 53 := by decide +kernel
private def t54 : ℕ := eval% threeBits 54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht54 : t54 = threeBits 54 := by decide +kernel
private def t55 : ℕ := eval% threeBits 55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht55 : t55 = threeBits 55 := by decide +kernel
private def t56 : ℕ := eval% threeBits 56
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht56 : t56 = threeBits 56 := by decide +kernel
private def t57 : ℕ := eval% threeBits 57
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht57 : t57 = threeBits 57 := by decide +kernel
private def t58 : ℕ := eval% threeBits 58
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht58 : t58 = threeBits 58 := by decide +kernel
private def t59 : ℕ := eval% threeBits 59
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht59 : t59 = threeBits 59 := by decide +kernel
private def t60 : ℕ := eval% threeBits 60
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht60 : t60 = threeBits 60 := by decide +kernel
private def t61 : ℕ := eval% threeBits 61
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht61 : t61 = threeBits 61 := by decide +kernel
private def t62 : ℕ := eval% threeBits 62
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht62 : t62 = threeBits 62 := by decide +kernel
private def t63 : ℕ := eval% threeBits 63
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht63 : t63 = threeBits 63 := by decide +kernel
private def t64 : ℕ := eval% threeBits 64
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht64 : t64 = threeBits 64 := by decide +kernel
private def t65 : ℕ := eval% threeBits 65
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht65 : t65 = threeBits 65 := by decide +kernel
private def t66 : ℕ := eval% threeBits 66
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht66 : t66 = threeBits 66 := by decide +kernel
private def t67 : ℕ := eval% threeBits 67
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht67 : t67 = threeBits 67 := by decide +kernel
private def t68 : ℕ := eval% threeBits 68
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht68 : t68 = threeBits 68 := by decide +kernel
private def t69 : ℕ := eval% threeBits 69
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht69 : t69 = threeBits 69 := by decide +kernel
private def t70 : ℕ := eval% threeBits 70
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht70 : t70 = threeBits 70 := by decide +kernel
private def t71 : ℕ := eval% threeBits 71
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht71 : t71 = threeBits 71 := by decide +kernel
private def t72 : ℕ := eval% threeBits 72
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht72 : t72 = threeBits 72 := by decide +kernel
private def t73 : ℕ := eval% threeBits 73
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht73 : t73 = threeBits 73 := by decide +kernel
private def t74 : ℕ := eval% threeBits 74
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht74 : t74 = threeBits 74 := by decide +kernel
private def t75 : ℕ := eval% threeBits 75
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht75 : t75 = threeBits 75 := by decide +kernel
private def t76 : ℕ := eval% threeBits 76
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht76 : t76 = threeBits 76 := by decide +kernel
private def t77 : ℕ := eval% threeBits 77
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht77 : t77 = threeBits 77 := by decide +kernel
private def t78 : ℕ := eval% threeBits 78
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht78 : t78 = threeBits 78 := by decide +kernel
private def t79 : ℕ := eval% threeBits 79
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht79 : t79 = threeBits 79 := by decide +kernel
private def t80 : ℕ := eval% threeBits 80
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht80 : t80 = threeBits 80 := by decide +kernel
private def t81 : ℕ := eval% threeBits 81
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht81 : t81 = threeBits 81 := by decide +kernel
private def t82 : ℕ := eval% threeBits 82
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht82 : t82 = threeBits 82 := by decide +kernel
private def t83 : ℕ := eval% threeBits 83
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht83 : t83 = threeBits 83 := by decide +kernel
private def t84 : ℕ := eval% threeBits 84
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht84 : t84 = threeBits 84 := by decide +kernel
private def t85 : ℕ := eval% threeBits 85
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht85 : t85 = threeBits 85 := by decide +kernel
private def t86 : ℕ := eval% threeBits 86
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht86 : t86 = threeBits 86 := by decide +kernel
private def t87 : ℕ := eval% threeBits 87
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht87 : t87 = threeBits 87 := by decide +kernel
private def t88 : ℕ := eval% threeBits 88
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht88 : t88 = threeBits 88 := by decide +kernel
private def t89 : ℕ := eval% threeBits 89
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht89 : t89 = threeBits 89 := by decide +kernel
private def t90 : ℕ := eval% threeBits 90
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht90 : t90 = threeBits 90 := by decide +kernel
private def t91 : ℕ := eval% threeBits 91
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht91 : t91 = threeBits 91 := by decide +kernel
private def t92 : ℕ := eval% threeBits 92
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht92 : t92 = threeBits 92 := by decide +kernel
private def t93 : ℕ := eval% threeBits 93
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht93 : t93 = threeBits 93 := by decide +kernel
private def t94 : ℕ := eval% threeBits 94
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht94 : t94 = threeBits 94 := by decide +kernel
private def t95 : ℕ := eval% threeBits 95
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht95 : t95 = threeBits 95 := by decide +kernel
private def t96 : ℕ := eval% threeBits 96
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht96 : t96 = threeBits 96 := by decide +kernel
private def t97 : ℕ := eval% threeBits 97
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht97 : t97 = threeBits 97 := by decide +kernel
private def t98 : ℕ := eval% threeBits 98
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht98 : t98 = threeBits 98 := by decide +kernel
private def t99 : ℕ := eval% threeBits 99
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht99 : t99 = threeBits 99 := by decide +kernel
private def t100 : ℕ := eval% threeBits 100
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht100 : t100 = threeBits 100 := by decide +kernel
private def t101 : ℕ := eval% threeBits 101
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht101 : t101 = threeBits 101 := by decide +kernel
private def t102 : ℕ := eval% threeBits 102
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht102 : t102 = threeBits 102 := by decide +kernel
private def t103 : ℕ := eval% threeBits 103
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht103 : t103 = threeBits 103 := by decide +kernel
private def t104 : ℕ := eval% threeBits 104
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht104 : t104 = threeBits 104 := by decide +kernel
private def t105 : ℕ := eval% threeBits 105
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht105 : t105 = threeBits 105 := by decide +kernel
private def t106 : ℕ := eval% threeBits 106
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht106 : t106 = threeBits 106 := by decide +kernel
private def t107 : ℕ := eval% threeBits 107
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht107 : t107 = threeBits 107 := by decide +kernel
private def t108 : ℕ := eval% threeBits 108
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht108 : t108 = threeBits 108 := by decide +kernel
private def t109 : ℕ := eval% threeBits 109
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht109 : t109 = threeBits 109 := by decide +kernel
private def t110 : ℕ := eval% threeBits 110
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht110 : t110 = threeBits 110 := by decide +kernel
private def t111 : ℕ := eval% threeBits 111
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht111 : t111 = threeBits 111 := by decide +kernel
private def t112 : ℕ := eval% threeBits 112
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht112 : t112 = threeBits 112 := by decide +kernel
private def t113 : ℕ := eval% threeBits 113
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht113 : t113 = threeBits 113 := by decide +kernel
private def t114 : ℕ := eval% threeBits 114
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht114 : t114 = threeBits 114 := by decide +kernel
private def t115 : ℕ := eval% threeBits 115
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht115 : t115 = threeBits 115 := by decide +kernel
private def t116 : ℕ := eval% threeBits 116
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht116 : t116 = threeBits 116 := by decide +kernel
private def t117 : ℕ := eval% threeBits 117
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht117 : t117 = threeBits 117 := by decide +kernel
private def t118 : ℕ := eval% threeBits 118
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht118 : t118 = threeBits 118 := by decide +kernel
private def t119 : ℕ := eval% threeBits 119
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht119 : t119 = threeBits 119 := by decide +kernel
private def t120 : ℕ := eval% threeBits 120
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht120 : t120 = threeBits 120 := by decide +kernel
private def t121 : ℕ := eval% threeBits 121
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht121 : t121 = threeBits 121 := by decide +kernel
private def t122 : ℕ := eval% threeBits 122
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht122 : t122 = threeBits 122 := by decide +kernel
private def t123 : ℕ := eval% threeBits 123
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht123 : t123 = threeBits 123 := by decide +kernel
private def t124 : ℕ := eval% threeBits 124
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht124 : t124 = threeBits 124 := by decide +kernel
private def t125 : ℕ := eval% threeBits 125
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht125 : t125 = threeBits 125 := by decide +kernel
private def t126 : ℕ := eval% threeBits 126
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht126 : t126 = threeBits 126 := by decide +kernel
private def t127 : ℕ := eval% threeBits 127
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht127 : t127 = threeBits 127 := by decide +kernel
private def t128 : ℕ := eval% threeBits 128
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht128 : t128 = threeBits 128 := by decide +kernel
private def t129 : ℕ := eval% threeBits 129
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht129 : t129 = threeBits 129 := by decide +kernel
private def t130 : ℕ := eval% threeBits 130
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht130 : t130 = threeBits 130 := by decide +kernel
private def t131 : ℕ := eval% threeBits 131
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht131 : t131 = threeBits 131 := by decide +kernel
private def t132 : ℕ := eval% threeBits 132
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht132 : t132 = threeBits 132 := by decide +kernel
private def t133 : ℕ := eval% threeBits 133
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht133 : t133 = threeBits 133 := by decide +kernel
private def t134 : ℕ := eval% threeBits 134
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht134 : t134 = threeBits 134 := by decide +kernel
private def t135 : ℕ := eval% threeBits 135
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht135 : t135 = threeBits 135 := by decide +kernel
private def t136 : ℕ := eval% threeBits 136
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht136 : t136 = threeBits 136 := by decide +kernel
private def t137 : ℕ := eval% threeBits 137
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht137 : t137 = threeBits 137 := by decide +kernel
private def t138 : ℕ := eval% threeBits 138
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht138 : t138 = threeBits 138 := by decide +kernel
private def t139 : ℕ := eval% threeBits 139
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht139 : t139 = threeBits 139 := by decide +kernel
private def t140 : ℕ := eval% threeBits 140
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht140 : t140 = threeBits 140 := by decide +kernel
private def t141 : ℕ := eval% threeBits 141
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht141 : t141 = threeBits 141 := by decide +kernel
private def t142 : ℕ := eval% threeBits 142
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht142 : t142 = threeBits 142 := by decide +kernel
private def t143 : ℕ := eval% threeBits 143
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht143 : t143 = threeBits 143 := by decide +kernel
private def t144 : ℕ := eval% threeBits 144
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht144 : t144 = threeBits 144 := by decide +kernel
private def t145 : ℕ := eval% threeBits 145
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht145 : t145 = threeBits 145 := by decide +kernel
private def t146 : ℕ := eval% threeBits 146
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht146 : t146 = threeBits 146 := by decide +kernel
private def t147 : ℕ := eval% threeBits 147
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht147 : t147 = threeBits 147 := by decide +kernel
private def t148 : ℕ := eval% threeBits 148
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht148 : t148 = threeBits 148 := by decide +kernel
private def t149 : ℕ := eval% threeBits 149
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht149 : t149 = threeBits 149 := by decide +kernel
private def t150 : ℕ := eval% threeBits 150
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht150 : t150 = threeBits 150 := by decide +kernel
private def t151 : ℕ := eval% threeBits 151
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht151 : t151 = threeBits 151 := by decide +kernel
private def t152 : ℕ := eval% threeBits 152
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht152 : t152 = threeBits 152 := by decide +kernel
private def t153 : ℕ := eval% threeBits 153
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht153 : t153 = threeBits 153 := by decide +kernel
private def t154 : ℕ := eval% threeBits 154
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht154 : t154 = threeBits 154 := by decide +kernel
private def t155 : ℕ := eval% threeBits 155
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht155 : t155 = threeBits 155 := by decide +kernel
private def t156 : ℕ := eval% threeBits 156
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht156 : t156 = threeBits 156 := by decide +kernel
private def t157 : ℕ := eval% threeBits 157
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht157 : t157 = threeBits 157 := by decide +kernel
private def t158 : ℕ := eval% threeBits 158
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht158 : t158 = threeBits 158 := by decide +kernel
private def t159 : ℕ := eval% threeBits 159
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht159 : t159 = threeBits 159 := by decide +kernel
private def t160 : ℕ := eval% threeBits 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht160 : t160 = threeBits 160 := by decide +kernel
private def t161 : ℕ := eval% threeBits 161
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht161 : t161 = threeBits 161 := by decide +kernel
private def t162 : ℕ := eval% threeBits 162
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht162 : t162 = threeBits 162 := by decide +kernel
private def t163 : ℕ := eval% threeBits 163
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht163 : t163 = threeBits 163 := by decide +kernel
private def t164 : ℕ := eval% threeBits 164
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht164 : t164 = threeBits 164 := by decide +kernel
private def t165 : ℕ := eval% threeBits 165
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht165 : t165 = threeBits 165 := by decide +kernel
private def t166 : ℕ := eval% threeBits 166
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht166 : t166 = threeBits 166 := by decide +kernel
private def t167 : ℕ := eval% threeBits 167
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht167 : t167 = threeBits 167 := by decide +kernel
private def t168 : ℕ := eval% threeBits 168
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht168 : t168 = threeBits 168 := by decide +kernel
private def t169 : ℕ := eval% threeBits 169
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht169 : t169 = threeBits 169 := by decide +kernel
private def t170 : ℕ := eval% threeBits 170
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht170 : t170 = threeBits 170 := by decide +kernel
private def t171 : ℕ := eval% threeBits 171
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht171 : t171 = threeBits 171 := by decide +kernel
private def t172 : ℕ := eval% threeBits 172
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht172 : t172 = threeBits 172 := by decide +kernel
private def t173 : ℕ := eval% threeBits 173
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht173 : t173 = threeBits 173 := by decide +kernel
private def t174 : ℕ := eval% threeBits 174
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht174 : t174 = threeBits 174 := by decide +kernel
private def t175 : ℕ := eval% threeBits 175
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht175 : t175 = threeBits 175 := by decide +kernel
private def t176 : ℕ := eval% threeBits 176
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht176 : t176 = threeBits 176 := by decide +kernel
private def t177 : ℕ := eval% threeBits 177
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht177 : t177 = threeBits 177 := by decide +kernel
private def t178 : ℕ := eval% threeBits 178
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht178 : t178 = threeBits 178 := by decide +kernel
private def t179 : ℕ := eval% threeBits 179
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht179 : t179 = threeBits 179 := by decide +kernel
private def t180 : ℕ := eval% threeBits 180
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht180 : t180 = threeBits 180 := by decide +kernel
private def t181 : ℕ := eval% threeBits 181
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht181 : t181 = threeBits 181 := by decide +kernel
private def t182 : ℕ := eval% threeBits 182
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht182 : t182 = threeBits 182 := by decide +kernel
private def t183 : ℕ := eval% threeBits 183
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht183 : t183 = threeBits 183 := by decide +kernel
private def t184 : ℕ := eval% threeBits 184
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht184 : t184 = threeBits 184 := by decide +kernel
private def t185 : ℕ := eval% threeBits 185
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht185 : t185 = threeBits 185 := by decide +kernel
private def t186 : ℕ := eval% threeBits 186
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht186 : t186 = threeBits 186 := by decide +kernel
private def t187 : ℕ := eval% threeBits 187
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht187 : t187 = threeBits 187 := by decide +kernel
private def t188 : ℕ := eval% threeBits 188
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht188 : t188 = threeBits 188 := by decide +kernel
private def t189 : ℕ := eval% threeBits 189
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht189 : t189 = threeBits 189 := by decide +kernel
private def t190 : ℕ := eval% threeBits 190
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht190 : t190 = threeBits 190 := by decide +kernel
private def t191 : ℕ := eval% threeBits 191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht191 : t191 = threeBits 191 := by decide +kernel
private def t192 : ℕ := eval% threeBits 192
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht192 : t192 = threeBits 192 := by decide +kernel
private def t193 : ℕ := eval% threeBits 193
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht193 : t193 = threeBits 193 := by decide +kernel
private def t194 : ℕ := eval% threeBits 194
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht194 : t194 = threeBits 194 := by decide +kernel
private def t195 : ℕ := eval% threeBits 195
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht195 : t195 = threeBits 195 := by decide +kernel
private def t196 : ℕ := eval% threeBits 196
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht196 : t196 = threeBits 196 := by decide +kernel
private def t197 : ℕ := eval% threeBits 197
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht197 : t197 = threeBits 197 := by decide +kernel
private def t198 : ℕ := eval% threeBits 198
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht198 : t198 = threeBits 198 := by decide +kernel
private def t199 : ℕ := eval% threeBits 199
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht199 : t199 = threeBits 199 := by decide +kernel
private def t200 : ℕ := eval% threeBits 200
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht200 : t200 = threeBits 200 := by decide +kernel
private def t201 : ℕ := eval% threeBits 201
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht201 : t201 = threeBits 201 := by decide +kernel
private def t202 : ℕ := eval% threeBits 202
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht202 : t202 = threeBits 202 := by decide +kernel
private def t203 : ℕ := eval% threeBits 203
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht203 : t203 = threeBits 203 := by decide +kernel
private def t204 : ℕ := eval% threeBits 204
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht204 : t204 = threeBits 204 := by decide +kernel
private def t205 : ℕ := eval% threeBits 205
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht205 : t205 = threeBits 205 := by decide +kernel
private def t206 : ℕ := eval% threeBits 206
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht206 : t206 = threeBits 206 := by decide +kernel
private def t207 : ℕ := eval% threeBits 207
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht207 : t207 = threeBits 207 := by decide +kernel
private def t208 : ℕ := eval% threeBits 208
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht208 : t208 = threeBits 208 := by decide +kernel
private def t209 : ℕ := eval% threeBits 209
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht209 : t209 = threeBits 209 := by decide +kernel
private def t210 : ℕ := eval% threeBits 210
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht210 : t210 = threeBits 210 := by decide +kernel
private def t211 : ℕ := eval% threeBits 211
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht211 : t211 = threeBits 211 := by decide +kernel
private def t212 : ℕ := eval% threeBits 212
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht212 : t212 = threeBits 212 := by decide +kernel
private def t213 : ℕ := eval% threeBits 213
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht213 : t213 = threeBits 213 := by decide +kernel
private def t214 : ℕ := eval% threeBits 214
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht214 : t214 = threeBits 214 := by decide +kernel
private def t215 : ℕ := eval% threeBits 215
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht215 : t215 = threeBits 215 := by decide +kernel
private def t216 : ℕ := eval% threeBits 216
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht216 : t216 = threeBits 216 := by decide +kernel
private def t217 : ℕ := eval% threeBits 217
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht217 : t217 = threeBits 217 := by decide +kernel
private def t218 : ℕ := eval% threeBits 218
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht218 : t218 = threeBits 218 := by decide +kernel
private def t219 : ℕ := eval% threeBits 219
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht219 : t219 = threeBits 219 := by decide +kernel
private def t220 : ℕ := eval% threeBits 220
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht220 : t220 = threeBits 220 := by decide +kernel
private def t221 : ℕ := eval% threeBits 221
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht221 : t221 = threeBits 221 := by decide +kernel
private def t222 : ℕ := eval% threeBits 222
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht222 : t222 = threeBits 222 := by decide +kernel
private def t223 : ℕ := eval% threeBits 223
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht223 : t223 = threeBits 223 := by decide +kernel
private def t224 : ℕ := eval% threeBits 224
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht224 : t224 = threeBits 224 := by decide +kernel
private def t225 : ℕ := eval% threeBits 225
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht225 : t225 = threeBits 225 := by decide +kernel
private def t226 : ℕ := eval% threeBits 226
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht226 : t226 = threeBits 226 := by decide +kernel
private def t227 : ℕ := eval% threeBits 227
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht227 : t227 = threeBits 227 := by decide +kernel
private def t228 : ℕ := eval% threeBits 228
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht228 : t228 = threeBits 228 := by decide +kernel
private def t229 : ℕ := eval% threeBits 229
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht229 : t229 = threeBits 229 := by decide +kernel
private def t230 : ℕ := eval% threeBits 230
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht230 : t230 = threeBits 230 := by decide +kernel
private def t231 : ℕ := eval% threeBits 231
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht231 : t231 = threeBits 231 := by decide +kernel
private def t232 : ℕ := eval% threeBits 232
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht232 : t232 = threeBits 232 := by decide +kernel
private def t233 : ℕ := eval% threeBits 233
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht233 : t233 = threeBits 233 := by decide +kernel
private def t234 : ℕ := eval% threeBits 234
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht234 : t234 = threeBits 234 := by decide +kernel
private def t235 : ℕ := eval% threeBits 235
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht235 : t235 = threeBits 235 := by decide +kernel
private def t236 : ℕ := eval% threeBits 236
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht236 : t236 = threeBits 236 := by decide +kernel
private def t237 : ℕ := eval% threeBits 237
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht237 : t237 = threeBits 237 := by decide +kernel
private def t238 : ℕ := eval% threeBits 238
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht238 : t238 = threeBits 238 := by decide +kernel
private def t239 : ℕ := eval% threeBits 239
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht239 : t239 = threeBits 239 := by decide +kernel
private def t240 : ℕ := eval% threeBits 240
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht240 : t240 = threeBits 240 := by decide +kernel
private def t241 : ℕ := eval% threeBits 241
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht241 : t241 = threeBits 241 := by decide +kernel
private def t242 : ℕ := eval% threeBits 242
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht242 : t242 = threeBits 242 := by decide +kernel
private def t243 : ℕ := eval% threeBits 243
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht243 : t243 = threeBits 243 := by decide +kernel
private def t244 : ℕ := eval% threeBits 244
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht244 : t244 = threeBits 244 := by decide +kernel
private def t245 : ℕ := eval% threeBits 245
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht245 : t245 = threeBits 245 := by decide +kernel
private def t246 : ℕ := eval% threeBits 246
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht246 : t246 = threeBits 246 := by decide +kernel
private def t247 : ℕ := eval% threeBits 247
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht247 : t247 = threeBits 247 := by decide +kernel
private def t248 : ℕ := eval% threeBits 248
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht248 : t248 = threeBits 248 := by decide +kernel
private def t249 : ℕ := eval% threeBits 249
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht249 : t249 = threeBits 249 := by decide +kernel
private def t250 : ℕ := eval% threeBits 250
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht250 : t250 = threeBits 250 := by decide +kernel
private def t251 : ℕ := eval% threeBits 251
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht251 : t251 = threeBits 251 := by decide +kernel
private def t252 : ℕ := eval% threeBits 252
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht252 : t252 = threeBits 252 := by decide +kernel
private def t253 : ℕ := eval% threeBits 253
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht253 : t253 = threeBits 253 := by decide +kernel
private def t254 : ℕ := eval% threeBits 254
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht254 : t254 = threeBits 254 := by decide +kernel
private def t255 : ℕ := eval% threeBits 255
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem ht255 : t255 = threeBits 255 := by decide +kernel
private def tTable (r : ℕ) : {b : ℕ // ∀ j, b.testBit j=true → Three (modulus*j+r)} :=
  match r with
  | 0 => threeChecked 0 t0 (by decide) ht0
  | 1 => threeChecked 1 t1 (by decide) ht1
  | 2 => threeChecked 2 t2 (by decide) ht2
  | 3 => threeChecked 3 t3 (by decide) ht3
  | 4 => threeChecked 4 t4 (by decide) ht4
  | 5 => threeChecked 5 t5 (by decide) ht5
  | 6 => threeChecked 6 t6 (by decide) ht6
  | 7 => threeChecked 7 t7 (by decide) ht7
  | 8 => threeChecked 8 t8 (by decide) ht8
  | 9 => threeChecked 9 t9 (by decide) ht9
  | 10 => threeChecked 10 t10 (by decide) ht10
  | 11 => threeChecked 11 t11 (by decide) ht11
  | 12 => threeChecked 12 t12 (by decide) ht12
  | 13 => threeChecked 13 t13 (by decide) ht13
  | 14 => threeChecked 14 t14 (by decide) ht14
  | 15 => threeChecked 15 t15 (by decide) ht15
  | 16 => threeChecked 16 t16 (by decide) ht16
  | 17 => threeChecked 17 t17 (by decide) ht17
  | 18 => threeChecked 18 t18 (by decide) ht18
  | 19 => threeChecked 19 t19 (by decide) ht19
  | 20 => threeChecked 20 t20 (by decide) ht20
  | 21 => threeChecked 21 t21 (by decide) ht21
  | 22 => threeChecked 22 t22 (by decide) ht22
  | 23 => threeChecked 23 t23 (by decide) ht23
  | 24 => threeChecked 24 t24 (by decide) ht24
  | 25 => threeChecked 25 t25 (by decide) ht25
  | 26 => threeChecked 26 t26 (by decide) ht26
  | 27 => threeChecked 27 t27 (by decide) ht27
  | 28 => threeChecked 28 t28 (by decide) ht28
  | 29 => threeChecked 29 t29 (by decide) ht29
  | 30 => threeChecked 30 t30 (by decide) ht30
  | 31 => threeChecked 31 t31 (by decide) ht31
  | 32 => threeChecked 32 t32 (by decide) ht32
  | 33 => threeChecked 33 t33 (by decide) ht33
  | 34 => threeChecked 34 t34 (by decide) ht34
  | 35 => threeChecked 35 t35 (by decide) ht35
  | 36 => threeChecked 36 t36 (by decide) ht36
  | 37 => threeChecked 37 t37 (by decide) ht37
  | 38 => threeChecked 38 t38 (by decide) ht38
  | 39 => threeChecked 39 t39 (by decide) ht39
  | 40 => threeChecked 40 t40 (by decide) ht40
  | 41 => threeChecked 41 t41 (by decide) ht41
  | 42 => threeChecked 42 t42 (by decide) ht42
  | 43 => threeChecked 43 t43 (by decide) ht43
  | 44 => threeChecked 44 t44 (by decide) ht44
  | 45 => threeChecked 45 t45 (by decide) ht45
  | 46 => threeChecked 46 t46 (by decide) ht46
  | 47 => threeChecked 47 t47 (by decide) ht47
  | 48 => threeChecked 48 t48 (by decide) ht48
  | 49 => threeChecked 49 t49 (by decide) ht49
  | 50 => threeChecked 50 t50 (by decide) ht50
  | 51 => threeChecked 51 t51 (by decide) ht51
  | 52 => threeChecked 52 t52 (by decide) ht52
  | 53 => threeChecked 53 t53 (by decide) ht53
  | 54 => threeChecked 54 t54 (by decide) ht54
  | 55 => threeChecked 55 t55 (by decide) ht55
  | 56 => threeChecked 56 t56 (by decide) ht56
  | 57 => threeChecked 57 t57 (by decide) ht57
  | 58 => threeChecked 58 t58 (by decide) ht58
  | 59 => threeChecked 59 t59 (by decide) ht59
  | 60 => threeChecked 60 t60 (by decide) ht60
  | 61 => threeChecked 61 t61 (by decide) ht61
  | 62 => threeChecked 62 t62 (by decide) ht62
  | 63 => threeChecked 63 t63 (by decide) ht63
  | 64 => threeChecked 64 t64 (by decide) ht64
  | 65 => threeChecked 65 t65 (by decide) ht65
  | 66 => threeChecked 66 t66 (by decide) ht66
  | 67 => threeChecked 67 t67 (by decide) ht67
  | 68 => threeChecked 68 t68 (by decide) ht68
  | 69 => threeChecked 69 t69 (by decide) ht69
  | 70 => threeChecked 70 t70 (by decide) ht70
  | 71 => threeChecked 71 t71 (by decide) ht71
  | 72 => threeChecked 72 t72 (by decide) ht72
  | 73 => threeChecked 73 t73 (by decide) ht73
  | 74 => threeChecked 74 t74 (by decide) ht74
  | 75 => threeChecked 75 t75 (by decide) ht75
  | 76 => threeChecked 76 t76 (by decide) ht76
  | 77 => threeChecked 77 t77 (by decide) ht77
  | 78 => threeChecked 78 t78 (by decide) ht78
  | 79 => threeChecked 79 t79 (by decide) ht79
  | 80 => threeChecked 80 t80 (by decide) ht80
  | 81 => threeChecked 81 t81 (by decide) ht81
  | 82 => threeChecked 82 t82 (by decide) ht82
  | 83 => threeChecked 83 t83 (by decide) ht83
  | 84 => threeChecked 84 t84 (by decide) ht84
  | 85 => threeChecked 85 t85 (by decide) ht85
  | 86 => threeChecked 86 t86 (by decide) ht86
  | 87 => threeChecked 87 t87 (by decide) ht87
  | 88 => threeChecked 88 t88 (by decide) ht88
  | 89 => threeChecked 89 t89 (by decide) ht89
  | 90 => threeChecked 90 t90 (by decide) ht90
  | 91 => threeChecked 91 t91 (by decide) ht91
  | 92 => threeChecked 92 t92 (by decide) ht92
  | 93 => threeChecked 93 t93 (by decide) ht93
  | 94 => threeChecked 94 t94 (by decide) ht94
  | 95 => threeChecked 95 t95 (by decide) ht95
  | 96 => threeChecked 96 t96 (by decide) ht96
  | 97 => threeChecked 97 t97 (by decide) ht97
  | 98 => threeChecked 98 t98 (by decide) ht98
  | 99 => threeChecked 99 t99 (by decide) ht99
  | 100 => threeChecked 100 t100 (by decide) ht100
  | 101 => threeChecked 101 t101 (by decide) ht101
  | 102 => threeChecked 102 t102 (by decide) ht102
  | 103 => threeChecked 103 t103 (by decide) ht103
  | 104 => threeChecked 104 t104 (by decide) ht104
  | 105 => threeChecked 105 t105 (by decide) ht105
  | 106 => threeChecked 106 t106 (by decide) ht106
  | 107 => threeChecked 107 t107 (by decide) ht107
  | 108 => threeChecked 108 t108 (by decide) ht108
  | 109 => threeChecked 109 t109 (by decide) ht109
  | 110 => threeChecked 110 t110 (by decide) ht110
  | 111 => threeChecked 111 t111 (by decide) ht111
  | 112 => threeChecked 112 t112 (by decide) ht112
  | 113 => threeChecked 113 t113 (by decide) ht113
  | 114 => threeChecked 114 t114 (by decide) ht114
  | 115 => threeChecked 115 t115 (by decide) ht115
  | 116 => threeChecked 116 t116 (by decide) ht116
  | 117 => threeChecked 117 t117 (by decide) ht117
  | 118 => threeChecked 118 t118 (by decide) ht118
  | 119 => threeChecked 119 t119 (by decide) ht119
  | 120 => threeChecked 120 t120 (by decide) ht120
  | 121 => threeChecked 121 t121 (by decide) ht121
  | 122 => threeChecked 122 t122 (by decide) ht122
  | 123 => threeChecked 123 t123 (by decide) ht123
  | 124 => threeChecked 124 t124 (by decide) ht124
  | 125 => threeChecked 125 t125 (by decide) ht125
  | 126 => threeChecked 126 t126 (by decide) ht126
  | 127 => threeChecked 127 t127 (by decide) ht127
  | 128 => threeChecked 128 t128 (by decide) ht128
  | 129 => threeChecked 129 t129 (by decide) ht129
  | 130 => threeChecked 130 t130 (by decide) ht130
  | 131 => threeChecked 131 t131 (by decide) ht131
  | 132 => threeChecked 132 t132 (by decide) ht132
  | 133 => threeChecked 133 t133 (by decide) ht133
  | 134 => threeChecked 134 t134 (by decide) ht134
  | 135 => threeChecked 135 t135 (by decide) ht135
  | 136 => threeChecked 136 t136 (by decide) ht136
  | 137 => threeChecked 137 t137 (by decide) ht137
  | 138 => threeChecked 138 t138 (by decide) ht138
  | 139 => threeChecked 139 t139 (by decide) ht139
  | 140 => threeChecked 140 t140 (by decide) ht140
  | 141 => threeChecked 141 t141 (by decide) ht141
  | 142 => threeChecked 142 t142 (by decide) ht142
  | 143 => threeChecked 143 t143 (by decide) ht143
  | 144 => threeChecked 144 t144 (by decide) ht144
  | 145 => threeChecked 145 t145 (by decide) ht145
  | 146 => threeChecked 146 t146 (by decide) ht146
  | 147 => threeChecked 147 t147 (by decide) ht147
  | 148 => threeChecked 148 t148 (by decide) ht148
  | 149 => threeChecked 149 t149 (by decide) ht149
  | 150 => threeChecked 150 t150 (by decide) ht150
  | 151 => threeChecked 151 t151 (by decide) ht151
  | 152 => threeChecked 152 t152 (by decide) ht152
  | 153 => threeChecked 153 t153 (by decide) ht153
  | 154 => threeChecked 154 t154 (by decide) ht154
  | 155 => threeChecked 155 t155 (by decide) ht155
  | 156 => threeChecked 156 t156 (by decide) ht156
  | 157 => threeChecked 157 t157 (by decide) ht157
  | 158 => threeChecked 158 t158 (by decide) ht158
  | 159 => threeChecked 159 t159 (by decide) ht159
  | 160 => threeChecked 160 t160 (by decide) ht160
  | 161 => threeChecked 161 t161 (by decide) ht161
  | 162 => threeChecked 162 t162 (by decide) ht162
  | 163 => threeChecked 163 t163 (by decide) ht163
  | 164 => threeChecked 164 t164 (by decide) ht164
  | 165 => threeChecked 165 t165 (by decide) ht165
  | 166 => threeChecked 166 t166 (by decide) ht166
  | 167 => threeChecked 167 t167 (by decide) ht167
  | 168 => threeChecked 168 t168 (by decide) ht168
  | 169 => threeChecked 169 t169 (by decide) ht169
  | 170 => threeChecked 170 t170 (by decide) ht170
  | 171 => threeChecked 171 t171 (by decide) ht171
  | 172 => threeChecked 172 t172 (by decide) ht172
  | 173 => threeChecked 173 t173 (by decide) ht173
  | 174 => threeChecked 174 t174 (by decide) ht174
  | 175 => threeChecked 175 t175 (by decide) ht175
  | 176 => threeChecked 176 t176 (by decide) ht176
  | 177 => threeChecked 177 t177 (by decide) ht177
  | 178 => threeChecked 178 t178 (by decide) ht178
  | 179 => threeChecked 179 t179 (by decide) ht179
  | 180 => threeChecked 180 t180 (by decide) ht180
  | 181 => threeChecked 181 t181 (by decide) ht181
  | 182 => threeChecked 182 t182 (by decide) ht182
  | 183 => threeChecked 183 t183 (by decide) ht183
  | 184 => threeChecked 184 t184 (by decide) ht184
  | 185 => threeChecked 185 t185 (by decide) ht185
  | 186 => threeChecked 186 t186 (by decide) ht186
  | 187 => threeChecked 187 t187 (by decide) ht187
  | 188 => threeChecked 188 t188 (by decide) ht188
  | 189 => threeChecked 189 t189 (by decide) ht189
  | 190 => threeChecked 190 t190 (by decide) ht190
  | 191 => threeChecked 191 t191 (by decide) ht191
  | 192 => threeChecked 192 t192 (by decide) ht192
  | 193 => threeChecked 193 t193 (by decide) ht193
  | 194 => threeChecked 194 t194 (by decide) ht194
  | 195 => threeChecked 195 t195 (by decide) ht195
  | 196 => threeChecked 196 t196 (by decide) ht196
  | 197 => threeChecked 197 t197 (by decide) ht197
  | 198 => threeChecked 198 t198 (by decide) ht198
  | 199 => threeChecked 199 t199 (by decide) ht199
  | 200 => threeChecked 200 t200 (by decide) ht200
  | 201 => threeChecked 201 t201 (by decide) ht201
  | 202 => threeChecked 202 t202 (by decide) ht202
  | 203 => threeChecked 203 t203 (by decide) ht203
  | 204 => threeChecked 204 t204 (by decide) ht204
  | 205 => threeChecked 205 t205 (by decide) ht205
  | 206 => threeChecked 206 t206 (by decide) ht206
  | 207 => threeChecked 207 t207 (by decide) ht207
  | 208 => threeChecked 208 t208 (by decide) ht208
  | 209 => threeChecked 209 t209 (by decide) ht209
  | 210 => threeChecked 210 t210 (by decide) ht210
  | 211 => threeChecked 211 t211 (by decide) ht211
  | 212 => threeChecked 212 t212 (by decide) ht212
  | 213 => threeChecked 213 t213 (by decide) ht213
  | 214 => threeChecked 214 t214 (by decide) ht214
  | 215 => threeChecked 215 t215 (by decide) ht215
  | 216 => threeChecked 216 t216 (by decide) ht216
  | 217 => threeChecked 217 t217 (by decide) ht217
  | 218 => threeChecked 218 t218 (by decide) ht218
  | 219 => threeChecked 219 t219 (by decide) ht219
  | 220 => threeChecked 220 t220 (by decide) ht220
  | 221 => threeChecked 221 t221 (by decide) ht221
  | 222 => threeChecked 222 t222 (by decide) ht222
  | 223 => threeChecked 223 t223 (by decide) ht223
  | 224 => threeChecked 224 t224 (by decide) ht224
  | 225 => threeChecked 225 t225 (by decide) ht225
  | 226 => threeChecked 226 t226 (by decide) ht226
  | 227 => threeChecked 227 t227 (by decide) ht227
  | 228 => threeChecked 228 t228 (by decide) ht228
  | 229 => threeChecked 229 t229 (by decide) ht229
  | 230 => threeChecked 230 t230 (by decide) ht230
  | 231 => threeChecked 231 t231 (by decide) ht231
  | 232 => threeChecked 232 t232 (by decide) ht232
  | 233 => threeChecked 233 t233 (by decide) ht233
  | 234 => threeChecked 234 t234 (by decide) ht234
  | 235 => threeChecked 235 t235 (by decide) ht235
  | 236 => threeChecked 236 t236 (by decide) ht236
  | 237 => threeChecked 237 t237 (by decide) ht237
  | 238 => threeChecked 238 t238 (by decide) ht238
  | 239 => threeChecked 239 t239 (by decide) ht239
  | 240 => threeChecked 240 t240 (by decide) ht240
  | 241 => threeChecked 241 t241 (by decide) ht241
  | 242 => threeChecked 242 t242 (by decide) ht242
  | 243 => threeChecked 243 t243 (by decide) ht243
  | 244 => threeChecked 244 t244 (by decide) ht244
  | 245 => threeChecked 245 t245 (by decide) ht245
  | 246 => threeChecked 246 t246 (by decide) ht246
  | 247 => threeChecked 247 t247 (by decide) ht247
  | 248 => threeChecked 248 t248 (by decide) ht248
  | 249 => threeChecked 249 t249 (by decide) ht249
  | 250 => threeChecked 250 t250 (by decide) ht250
  | 251 => threeChecked 251 t251 (by decide) ht251
  | 252 => threeChecked 252 t252 (by decide) ht252
  | 253 => threeChecked 253 t253 (by decide) ht253
  | 254 => threeChecked 254 t254 (by decide) ht254
  | 255 => threeChecked 255 t255 (by decide) ht255
  | _ => ⟨0,by simp⟩
private def allBits (r : ℕ) := finalMask (fun s => (tTable s).val) r
private theorem mainBits_sound {r j : ℕ} (hr : r < modulus) (h : (allBits r).testBit j=true) : Repr (modulus*j+r) :=
  final_sound _ (fun s j _ h => (tTable s).property j h) hr h
private def extra (r : ℕ) : ℕ × ℕ :=
  match r with
  | 5 => (0x382989c6403c98ef8952f729f00db4df00440fa20006ab5861095a02d002261ed,4)
  | 14 => (0x5039d4a1803b82bf131b4ec1c01da20e04a2ac05900ec9744296b51dd807531cc0a47bab74039d154119fceefc01c8bfd04b4db89100e3330c44cf3b61006fa0cc26865c33407706311148eeae603b5ac882dbae30900da98a01924ec4d8064d90853f2403d8031bc4403bbdce3a01840570c6ca2e9200be7be8263547f3805d376622de9a2c802bd88811ef4ce1c015ada88c47e23be00a68f740404f12d804c95fa0e0e6e6ac025b002012c9c0740326dff0092ad859007c955c5e79024f003a33f622634b1ac0486b64,25)
  | 15 => (0x5723345900f717244459de3e807b89031641cca2c13dbeb48c48a4c1a09ed4b040c40fb1d82f6970e15ad62d3c0fb3cc811a04f37c03d9bc89091b7a5605ec6fa407e0fc4282f55aec30ed930b807a7ce32ac620adc03d13b308f7e780201e887901476f5ac82f43360122d70484179defa09b25674e0bcb7718951e758201e5afd44f69386f00f25d9245ff5ce88178b9d51132ced5c03bde5303a45d67701deed3412f0f55e88ef70820e1e761ac0777480179eca45c03bb4fc91059748601dc80d0492739ef00ee1ea8340288eb8077058b18a54865c03b803901d7aeecf05db0214a34a9fc302ed5dc41166705cc0f693d006a95b6120fb47a690fb973e601d99b685d6d29a503ec503c4c48d7c081761f5423036e12c0bb06e00d19616d201d825304f87364f00eb3cf64940da2980f57b080a40d1cc60baafa88cf6e1fe201d50aa88f46b63702ea6f6a31648f97807501b91a3a41a3c03a7c980beb24b5e01d39678115ef48b82e9234e0d16b64bc1747b8113fb4d5940fa3c7e0b78654b201d06c008b95b73d02e7bd2e0bdf775fc073c42a03a9bd68e0b9d4de81029f0b305ce9e3427eacae082e7485823b29c3480736ddb023fddf8a0b9aa0204e9a9b1105cc8680256155b482e60cfe11a8ade1c373064313b94d45c0397c738c57e39c201cb092c4bb5368900e5818a25b09b3981f25ebe25f46b5840b8f3c0814c5ec8f05c59f8c0655775781e2376e1153ad6ec0f0cdc919cec09b413817f014a1f245e01c059c84585368900ded81c0bdbb5c3406f2d5c033abcd7e0b739c789686684a07b9cb6ca52d8d4b02dbe89632fa83d4806df09a15244b704036f6bf8b31250de01b7af6ca49a8fd302db90580e3db200c0ed9b3b0709b908e0b6960284ba689fd05b466f4233ad3bc80d9be0e4f2bd00083ecc6c5066359bbe0760b86048a99a3305afb7e48c64b20500d7c8d8038b79efc1eb9d4e266069a3c0b5c7bb0b4264b0e01ad008054492c0f00d6611444aad96e816b254a263069bbc0b56b1083c16bd0d05ab11440d3770d582d5709c424559ee816aac2d15a84a5040354c0a0bcf63aae01a9ef1c4615333700d4478a4a53d574806a19ed25e929d94034dbbe8bd3237c607a5a1c8a33e8b6f02d1b83a0906b5c840e7d660119bcc584033b21e12f8548b605992c68102cebc182cc2e9c4418d7d180e58e14185d4325c032ba8001ba9d9b30595a1608ff7ab0700c9c9d65114c25c8164d19f14194a9ac0f241b588ebe5dfe0190d4c84b252d2900c77eba48c65461806395c3051bd97ca0b1c6480936a5b26098d97cc20bd4ae885c6b61a10c2a1e3c0e356210700563520b1122a0233ecc7b058236484b572a7504c05e782f1a879982601fe202f03a82a06ff76b816f5d28f037af89c5d8b0e5700bcf9a424ae9503805e568f17164430c0eec04993cff055a0774b6e4448f2a6100b96c4448b9d0d8825b40e401955a15e06d57598b17a260e01632014114cdf1a80b0eff64297d36780585f8c2247295240ec2873008fecd45055fd184081ce52e82af50c40212b337c1579ea81396c7fdc02b33d2009c1c9430156d688115ed97482a71b3e28a48c7780530cf315634419c0295bd18aa662132014964bc87c3992d009792f4291682ac804ac543,146)
  | 21 => (0x4166c0b000c70b94660f8ed48061692208886dfa00954f57,3)
  | 30 => (0x17ac4ac7c05d3eb50858b784d01e316e806577ad5806eaecc03377b924030cdd8083ed67da016433f009d1e9d500b204e08a1db28b005639d205a336b48264315408723131a0d2031a029e1c365007dc8249445a09d003aebf00324b526401d30e3,12)
  | 31 => (0x270dabc5c03dc2c684369ce4d01edcf3024f560a080f6a27433278ea6817b468a0abbd26b603d88d39478b45ce07ec161817b2f33c82f523045562c3e283fa1d6f0aa5524fe03d004d88a9a78a203e6e4404e71392701f31bfe29909b1c80f95fb5257c6cf4403c7fec8b8ca59ea05e31a2c6a0107a701f019b846c0dc408077960826162c2540bbb3490093af6070bdc54085471339901ed502a05857c85c176a7e80110deb4603b4fe190f87741205da0a188c5ab85b07eccace0abab93a41762a700197de88a03b09b714baf30a203d7f4a8621121ad02ebf8ce33cc88e282f5ef0b12874e2940baaa53047a6b9d503d4b0689c63aa2902e9ea840d8375f042f4e85e098fd550a03a634f0d06e17ee03d31a00852fb98302e90b0a3458834380f468c0180d48f0407a31db10ce971ca0dcf86ec58672e1701e799c8340c84db80f3b8171660cb26c0b9b6b10ca522dfa05cda37c0b7d76f880e6ae462db394cb80f27df81965c4f5c079273984cbaa1070bc9063c46ff37d302e471e42fba918f80f23253110ece08c178e65c8bd0248a605c6c6d8443b380305e3294c2e76935780f1874a0207bdb4207880fe8bb92499203c377589acba90f02e18df8333e85d780f06ccf0469bc6f203831b0030d6d70d01c0f078623b1b2b02e04c680e287336c07020df06e739d3a037fbc80a8da5e7605bf925058cb2a9f01df2f86334a840f80ef8c6507aeb87920b7baa004d41814501ba8a3058fb297f01dccfca26a7996380edd24e1320ccc3c076d02212e9f556e03b5f52462e715c901daf78632e1839780ed5dff076ed81f60760f1110843698201b011a40576f47f82d7fe0a52444602816bf74915494aefc075efce80a66e8c505aee40020a6d80380d4a70a10dbaa44c0ea1d2518634536c0b4fc8688af6667e03a7e3bc9732a81b00d3e5660e42b037c069db9d07d55696e174c4918408aaf2101a4e0e062bd0e9101d20d6a2920960c80e8cc0e0493bb01e0b461d680fede36f03a269b44aff308701d125da4bba5337816845b316e3482241b421790c5321a5203a072f80db76ec981d02a4051e2c0748668061127f62592c0b3ba8d81d35db9f019dd304633d024502cdc502239798698166dc0f04f95a3ee0b34e729449d13e201994b901facd3d581caffca02077823c164ef49232beb18c0b1e80f0bce22772038c257889b2acfb00c51a880be1b036c162139124062a2ac0b0f80f0c02a11be0385935c573b206101c27da0022976b3c3e0cc7f162cc76440705c8d09f4e50120382cce40ce569b080c0b4ca0686b4be4160374213b7c9f4c0afd88a0bf8e046e037e88149f8d850500bf02c44fa142a5805ef97211c7cad1c06f6cb2828dec2530578edf05db30ad101bac8a80e016899c15d2458017a3a8aa02e6f9e88a9a5322036f7f681ae2d15880b6947a0e3764d9c1dabbcc11f8c9c140acddda8166eca3d0b65d79c5a1b104101b2d97249114f75805936a4118449ce406c980a0b83600420362bda087fca55702af8ea22cf9865880d78f2f0656d33160ab5206130d91e9603592ec05395195502ac0502259d90c080d57b0901abb8f620aabc7681e76bc350555a37c0cef602d80aad01a06c06efcc153bc8d128ac8184069ce5690d11420a05497a841584cf8980a47bfc2263907b80d1b14f118e47b941680ff10ac920bee03404d60550f030d029c01e82224895b80c60be2,152)
  | 37 => (0x188c7191f80719404,1)
  | 46 => (0x1673f4b601dbb6c0d6660f2a00ecdd50067cfcb28075c2a043045e55803aa59b052cdd5f601d0c6700c86f81b00e64c6048d53b25007230ae5510447e8038b8990697dbbe601c1b2c041eecb5d00e096581f0f6869806f54420867bb54c03784472a86e063c01bb8ff85229996b00dd0d302284e185806d9602317fcf8cc07563a612a04d68c018331f8417ebd4d00c0c300595b2a1b005f955c06ac79df402f66e5136c2cd4a077818e0199de75c03bb6dc4217adb04805cdd9e23d59a92802df7bf0483dbca6016791f008c6e6a500a707a81ec4d705804bbb2c10f0a22bc0242a2d039a3a5c6010a99a0b59719fd01644c884ad1a48e81b113b22abe87758011e827,32)
  | 47 => (0xae3d117607dcbdb0138df7d70bec59b81c556e2882f4c0ce238c9e19807a32cc159f4cfac03cf5d783946dad305e767f496a2b37102f2b716075c7c6f40794e3815ab4cc2c03c6388854fa87d901e2a1201555740f81f123f60302bdc3c17880ee263c6c28c0bc33c008dce75e601df24b82952cc3c80ef679654b2c5d38177ac781771ca93403bd5790543a876701de8eb8578b317f03ef33522b9b98e6807797e7196b469d403ba5ce93d53516a05dd1650531734f703ee710626be9c258077331017e849c640fb92d28954e72da01dc4aa44ea3378b00edcbe810c571c44176e2f723b9add6c0bb688c0c386461601db3b781392f44f82ed74f4345386db81f69554110a4eb3403b484a81e76edfd05da05a00c8af84882ecd33c06c2bbdc417639a11a65c01b403b07390cc862caa01d62a341a70ecba82ea36ae0de8b579c17501ad035bbdc1e03a7a3001f8deb8905d3cbe064271bcd00e9d6f0529e4c23807489e91500cca5c13a40970913a715601d1fa2c0fe4f56182e8d5d42d09964a80744d26087eb808e13a1c4301fa5ea6105d01dec457b392704e7f3e40969797e4073b0f0169e4ac340396df201426ee4d05cac964474737d300e4b21a02dbbc16c17255201963c4ef403915ca8cfea06660fc838e849df36b104e3906a087ab98840f1bae8070d59f42078d1260288ae0f105c6332c0ec5740081e224502aa2979081f0d7b71201cdab40385ca28aa2a5e3601c23d4425c4cfd981e1011a10716f06406fe78105ad5b3de0b7daa504b5295d705b8bf801520ed5281dc171827c398b6806db46b18bec5714036d25b8bcba41a207b68c8847fb34bb00dadf06057c79d0c06d6a0118c3453440f694e489c8a634e09b389e89204ae4f00d74e04080cb7d7c06ba0f92930622b40b5b2840b3ea4b4a01acca5446bd33b500d66368068a789ac06b2f020310bc6820b596fa01c21e14b05aca27c24dec41780d57c6e22e099be806a750806d6d8baa1f5382480eeee58b03a813885af1231d00d3e4f82a4295628069bd57182445b1c0f49fea90f33634a05a141705fef172300d076882aa1943b8267b6331546ca114033a1088af9a49ea019c2c6c1c295dd482cd5f7a434458358065f6a9173bc6c74032d2df0a6da512a019619f81de8d7b282c975720d606ecf42641307012bbbc221f1a05683cd9a7cd058c75d811b8e7c282c507a80ce3ae7ec161e5eb01f95b4620b0dc9b0ad06436a01865b8016bae14c8cc2fc7e2e958a4f81e13b1e11facb0641302c0889e824fde0980c1485fc5053b00bfefb6095cb242415fcabd05a7b7af20af602081fa6cc3b017a1a50514924d300bd0c9c0c486d99435e6ae214ac48bf402f05d589662500e0773cb140c2f665a82b73f602682924d805a3be8020fd9c9a02d0990135b5194e056424e81a7b4cfe82b11b1202e4b29a4156acb706543006a0aa038292eef1996014f10a818ccc13d80a67cca27d28d7d805305cb010db86e2129293f8a5de287a014668cc48771c53009d8c8c079aaaa4414e4e2d,136)
  | 53 => (0x12a966b4a01ec884405577ba40170f06c26eb534c401d4269,3)
  | 56 => (0x38444a00801d96cc8bc55577200e93a5c5bdeae7d0074144e66979ce800b9a79912276ed8401cb4990b5f15e360ae59cd0e5ff1abe0070946823bd5d748037f90d12faae26401b3e8e0ccfd264600d01cfccc37353a0061dbc6430f1ba400b0eb6d147bac534018034f1c44e329400b9c4d4daef26be005c3e5a521b0751012c525627d286da00552a3a13b4c3adc04a402acd75f25fe004f3e942ce2d13b802750a816e667854012f8cf8bad332760093eb8899561e700145121647df14af00227b82,24)
  | 62 => (0x25a3ad2cc01da59f930dd65a600ec0e94189af18780727f4e551544c38038fadd04489db2407c0918045c2c34700decc5c0c1f77b5806a2b0a10c3b00ec0333ebd022bddeea019710584dea93d100c3da0060dd9e5d82e0526004d4bae5c03022462670aa77c01810a391fb3649604bd7cdc193f6815805a0c7048b357c5802cc78603013ca7a016466084594a66205ae50181b5163ec8056f8000f286f1d402aff412366ac15c01525b410ce3642600a1e76062770e930150e07849bccaea80134ca2,24)
  | 63 => (0x11347784a05edb2cc45353d2301f67f6625e09d9c817b1e8915a44d25407d8eb6094f6773a03ebd6c866df1b5902f5ce90353985b980fa5bd42596ad12403d2a3189e66722205e869c00774fbfd85f3f08e26d49cdd80f9e8072661ec37c0bcd7c08a69a6c5e05e60e784f0d38cd01f2fb0c0f5e74eec0f8e90c0877d92d603c745e01ba6f22b05e38db087a5bb2900f106e4505cd326847864461452cdb0c07c19e103059e22503df8ee062f3218d01ef846828089b8c8177800d25442ce5c0bbb9df88cda756603dc82e0472b3a7d01ee1d1c07d97b8640f70cf92a79a082c03b76eb0befa4e2205db535c145b73b581ed74b653f748a9807684cd23426e07423b41e709776713e05d9928824d8db3583ebfd8c5188cfb68075dca31a3b424b407ad4119278d669e07d56b682705532c82eaa6b4098179ea417544b4099c3547a0ba92b504261c4bd05d3873021f0e0a580e94d9629a8998a80f46e7c08f6d6f760ba27af84bd6a9a505ced4309155b3f900e730ba0c85b66d40f308f2173d49efc0b9718c09ca26aaa03cb63986565153506e574640d0675b940f2b36616af4aa3407950e18899270b603c95bc05bfd28ad01e4a9a8250b9b7183724115019f5dfae0b9168594da31bda01c87a8459df2b3501e42bcc04747b94c172066e1813c851c0b8f6260ceda125a03c78fac61e71d5702e2bc881301a814c0713c9315184c01c0b8827480f66ed6503c266085fb1211501e0f8e4104faf87417053aa2676ea70c0b812830abe65be205c0226c24c0d29580df375c5241c96780ef310a13d34c9b407785f99150f68c205b9548ca212990f00dc2e2c0e287240c16de0d4110ccd734076e395091de68d603b5b4300c4ef30082dac1400da7b23cc0ec181723582c61c0b5f5b100af6e87b05ae52300d49715885d720c6279a980180eb3e8811024d0bc175877f09e825f6a03ab55309083aed101d5896e04b97938406a8ab50383dc07a0b52d9802cadd2c10da963604d1d301102d2f262231d995180e946dc091550492074a2f60c4e2207e0ba4c69850ef2d6105d2465a0fceac85c16908b107d73662603476aa10c7b648201a2b56022f74c3280d10fec051c784cc1682b8f07c3d64e60740b5988dde632a039fa8708976b0bb00cfce022e6d8ece80e7b8e412f7cbc9c0b3926211a8b5c12019a780096e1a5a300ccfcb80f59ab854165bf9413accb1cc072cfbc03eb9a9ed01966a18626f049501cac2b828d594fe80e54d522880e19940b265810c36e11920592e9000d676bc280c711b82df88cca80e29f8a17c6c408c07126fd01fbad23f018927442038cab181c47692479f54a78261ecc515e247fec070a51d894e2571a0d842d3459c51bdf02c1c7800b90aff7c160a7751290cad4c0704f3010a7759c6058159384edb281d01c013904ccfcd83815fee3e14e5c8e1406fda528a8364446037b5c685ef9046902bc90802c968ca980ddd3d3170743ebc0ae4561823adc351056e953c050b696581b7246a2633928280da385413bcc72b4069ea848b06a00c6034941c4158ec0f7819d132c492dc581814c6d000403b39fe0a5abc788b4a30ba032914a851e704050194892822698b1680c8693f,143)
  | 69 => (0x20a15cb100737fd808f933ac8015d14b00e49e68400aa96c982d632e300d16c682217586e4025d99b,5)
  | 78 => (0x63ef22890075f8fc4e03d738803a405901b65ee6201c7ae905232a04f00e3728007d4f7d1816532b829c398738031484b0129dda9a017abf181b06e43500b3b8c41f02dbee00d47b320ee66f2ac02a20d41610c9084013651e837f2ba7100972e5c539327e10049a5040397b230c0164b36,14)
  | 79 => (0x44833d6100f700a626eb9d33807b47aa05d93cd0a03d142913355620a05e8867ca93191f702f424302cc4988c807a0aac18034a1fc03cdce089aee734e01e666584a413aa900f21a6423cd9d978078898914f44d4d40fc40c1034c9de0d05e14a10255b5bf982efacb62d63971c8077ca5817794a8740fbd1ce91a13717e05de80dc1bccecae82eeb0e00665bc4d41f72d5907beda0660bb8f5c8138af38105dc63740756fa7780ee30ac322b8edc8077126b13e1cdc940fb864008a6e75ca07dc2f6c9a86adef02ede8b831bf8fb48076ca2c186948ac403b16ce08852750e01d84104981cafcb00ebb70a2bc898148075989b18bbc7cdc03aae280512595f105d54bc01a5d6cf782eaa14e103a7200c0f52cda0a02534f20ba69f914d4927a601d337f4649f1a5700e97ff8116caf6041f4ba2f1873c832403a41d114ed51eb605d0f098893ab81d05e7b8b232178d398273d85d0259bdf4e0b9baab8163eedf503cc609c4aad371f00e6123c2dbd94e78072e93e043a3ccf6078face12747625209c7419c040ef81f80e375cc4f9c516e81f173b0086e577320b8b5140ae6e5af201c499eca7a380f500e23aea294098aa81f0b9ca0374dd0c60b844d78cd7613de01c1ac648a7ab57f01e04b7202437b83c06ff4cc07503933a037f46481fa2e52905bf2b9c447736c503defca44751d984826f64c6157e4b59c037a5ef84895a5a105bac34014a8ee1585dd0b2423d69a6681ed671124e66b89c176a4c484b0282df01aff4b05b33245f00d7939c0f4a6f30c0eba59828c3a485c0b5c25c8a9be575607ada1b0046d744782d6a28e0cc2b31fc16b36081573ca9dc03584fc12823581205ab8934047af3ff82d5bf722c0e93d2826aba7514164bb9c0355ca481a1ae1b701aa7be88697b2ff00d3fc0a30af8ab48069f69e13b74bd6c134f8cc9172b623605a77ba0938aaba502d364664ac954d480e9a92d12064c8ec0f4bc8184081af9b05a5713458f3256d03d2ad004fc6cc818168e2f42500aa9cc0b45570897765e22019ba7445bc91e5900cd081429f4946380665e7b1177cc25c032fbd30234dd4d905976ecc46092ffb03ca37d824cf975b8064fda1023fdbbca0b27be28c1be1c120193600c475b2f6707c99b0c0824b541c16487900521d98f61b2027f10fbd5d0e058f0a488559af2f02c75c3e4e394cce81638a2512db4af8403114e90bff6161e01877cb020a6c31880c2ee742a6591da82616ed911164b5e4030732203d5a9c0f0581ef345ea50d4f00c03a58226e9640805faf9a16aec60bc02fbbc38ae623c52017c151447352a8303bbb91a2dff88bb805d4255113bcaa540ee8bd681281d23503744bb892e2a09302b772ce435ad3c28159cf4404bed789a0acbb470888e4ece0163522c5089202700b164c4023d737fc15863ed16bdc1fe402bdb89919874416015ccbf0484f23c900ac552442c352478155d65f05b9548b202ac5649141943760153bb3c8d729ea302a8a22628b38cb380538bd9252264f040a9a3878188ab291033ac5f01476c368809a893e244e88ff804760f2,138)
  | 85 => (0x27e8dca7c03b23c210616f16201c7c7788ffb726f00d49730a6d3114100e782b222555b5c402f779885560b4fc0771ce40903d68df00b4153c9bb11de900cbe1f60e9fa326009b59bb,9)
  | 94 => (0x4739c73d00edd32023b562f08075d71c54a8c943803ab6b402983ed3601d286f0386ada9f00e3c6dc161af36800f11e8e09197b1202782656027fde8b601c011010df3757e00ddc64c65c0971280e9b5fe23f35b9b4271954824daabb2c016ff17098a264ee02b22168649d0abf03576462265658bd406b4580063839bca015856c842e19ffb009bc3645ec7926280c5c5d601cf3673805fe99c,19)
  | 95 => (0x1522b28aa01ecd2dc0e397a2082f63af206e5bd1b407ae5251a28c566407d724a047e6c49b05eb1834a7e797fd02f5812a26029d7480fabd61112acf2dc07d23be88e7a784e03e8b1700b2d7ad382f3f2e2080cbc1fc17988b504bbdd78a03c4935131d760f205e079b010bb76ea82efbd3a04687d0cc1772bf62353ee13c07b89ff8aaf265e203dbd2d404437afe80ede532021f7d7c4176e65a03a7dddda0bb5f7d09b766fd203daeff4a94788bd02ece29002d07d24c17612f20607bbf9203b02848a37e6a3e03d7bb2c4bfb383701ebb96024d89c658175552927132aa040baa076940fb477207d3b590518334a701e9ccb8131caa964074a9b11960c5d340ba3a5f8a2da68da05d1bc7c60c122a305e88b284a1dd9048173e8e2179bc98d40b9e05f8ad765f3a05ce46009e7fa5eb02e7104a12d26abac1737a4225742bf140b9435780f02ef8103c94ed462a51c8302e46b42055abb47c07218b418d7c69fc079088b0aa9a5fb203c7cd845d8f260101e3bdbe4477db728171946614584caac0b8c698847ceafd501c4e12861271ed305e262c023d19b7c80f10a8712654d95c07880e614ea70cc603c3de2c06a7772e82e1ec642e52934b80f0e8c716764a844078439200d09ed8d01c0d5385f71212b02e029ec30b18e76816fe83206f459ba20b7eaed88b366d6e03bf08e88859b5ed03df3b724f4ed11e806f9b610635daa060b7c1c41460f2fee03bd46ac0ddcf36a81de9f7848a9d85f816e824e21806d55c036ca8f0c6ea27ae03b5c05886f1b4d900da4a5c4b8ed551806d1a1208ea33f66075d4ba8ae4652ce03ae0c5021a2d68382d68cc02c5893aa816b395e194540f2407598f68c876172e03ac79e46519017101d61466524443b9816a935f2457eb72c0b5194982842d6b105a8146c8cc3b09301d3ea382c8392e880e9eb4417e746864074efc60b7be430203a741b8644305cd02d33bce4ca45296816992161192ccaf40b4bb2813327480205a2c9088d09af7100d0f4f429cf954080e8423a063ab91be034128602ff5cb4101a05d1c87a5b13d08cf6d502963956780e7a70313064bd3c073c59e8c67a0b66059d3f4c93c6a98100ce45a603397879c166bd84184dc41c4073598b13291439a05974f9c94c5a75b00cb5e182f968ac380e59d24272ba6d9c032b8528b93a370e0395b31c1d87597182cab9ae0704b64841653013021edbd1a03295aa01e61d785019486a45d2119f502ca160c4aa7d2ed8164954527b7253440b244560c14a1a520390085408716e6f81c7d676236a97618163a00e023ebb4820312b688c16a0e060588caa85b191aaf01c424a402f176c1c161731f24fc292140b0a1af00b7dda8f058443ac1980dc5682c1beb202d0b69040e0cf5501d5bb03e0b0021a8a4de49ea057fd6b45e0d0ed901bf546a22ea961b80df9be907d9d0dba0af803b08a0a57ae037b452c1e3acb8381bd41ac4cfbcb8380dd5b3b22262a5f40ae9a1a8af8632b2036ebbe0493b275701b5b0362d8086df80d9bd8216e941e8c0ac65860985a45d60b5ebd1c0a5b63d980aedda6055ab1b84057351c11e248a940aa439b02abea4e5014e5d5047eb20f701a5e08e27e28d2480d291101230c80340a939948ae5a07320343f2d405815a788297ca7642d3cbde8149cdcd,147)
  | 101 => (0x1862e983003ce42d293ec732e01dbb0844432b99c8068d26493dd05c38073651e1927e5862018c56e09617674801b5ebc11b2a1cf900c85980822e1442805a3f5d,8)
  | 110 => (0x89b7c6a8076b1e412016ec1c036226a1a4b40d7401a94671181f69ea00c175c4462b3693005f73762e9c9225802f446d18c245a5401729be80cd2ea5f00b5ee84505b3093005a73a850c9c9978028faea17bec264c00fb67d0a5b745750377d4641a4d4493802be40c034171de40154775,14)
  | 111 => (0x12fbaf31417b782c154ccd77403db02203f91d43b05ed229c16bd747881f65a9409ddbb67417b19b81485cdf741fd7ec48c84e43d601eb46985d672cf500f5310a03cfbe0cc3fa416411c5cf0d403d1ad60a6ee6cd601e87134089afbb480f4062a4f90d4fa8179ca9f14e8cd7f403ccbdf0d24a21e601e590545a8b2f3300f1a6983084930a8078c38912184eb6c03c28c183fc1ce8b05df6a8047413adf03ef986c0b80790140f79cfc16444bf6c03bb5970a2ce6c6a01dd815c4ec737ab00ee7d4c11f8af5dc0f720c40a0fd40e61fb5e2b01c8aef1105da33bc5c412b8500ed14202e8f952d8076883f217cae8dc0bb076b834e1dacd01d83634489d398300ebffcc49755a2980f5f5d20390bdcc20baf93b0b1565e5a01d729241494f2e182eb603031e28eb0827578411738ca77403abad68b2be5c4a01d58b3c4e97369500ea67660563bc16c174f12311be4e55403a706500985f38701d35f885f1b260104e99b6050ced0b38174bebf16d2cad240fa46da03229db3d05d0b3a066af128500e83e820e7c74494173f34f0a20308960b9ab2b1427b40b205cb833067810b2103e567d425129b7680725aa8110ece14c039106c04cba9eb901c6b9a4a026a15302e34e68296798c280715ed721716dc840b843a309de266b601c0be006733009d00e00c442844990a806fbc210844b75020b7c6b704da5808105bc68dc10cd715380ddad5a333682de806ea80914a4cbf0c037365e82aa9da4305b82d3010eb70ae85dbf3ac328b867881ed9b35178e4842c036cd4f889a2697601b0ae5c9222ae6d06d7e99c0bc17498416bc8552916e319c035db1594a79091a07ae9ce864810abb00d6e1b4239199d1806b40dd28ade4a7403589ee81015e64f05aba1c8072ef35b81d5a61e06e0b813c06a24eb1910c1fbc1350995011d1e48505a7ccb056dd286300d3a45e2c2e932e80698b8513264c0c40f49fa50c5421b4a01a187ec605b140903cdf95a4f8d4bce80e6f1c70890d2fe60b3768401be2db79059b09801a2ae14081cd58ec2823958a806547dc21d56bacc071e0c88c3260aba018eb3889051a96502c630b22f70891d8062fd740248db3660b104f80a2ce4e6a0185edfc971d9fd902c1173a0af5b0b6c2607946275ba4a140b036d61103b57f2058114f807d16bdb81bfed922e2c8a55805fc96011254b24c02fd9b38b7fe2a0a017d96205d8b102d00beb9d60bb4aeedc15f0e8503ecb99a206f601e8995650da017a332c496f2a0500bcbd02252f948d805dc31d12094a4cc02e4c1580b65d159016b74cc58e7147500b3d5f20551b2acc15955441474c787402c0c6e02baeaebd015dc28c5b2d026300ae55f0093c6e1142d7081b1402c7b4c02b71c58153ebecd0f4bbd5889919a9b029bd7ae298e860e804db577,125)
  | 117 => (0xeadf60001dc25803040db6a02cb54200364f8ac006515de2169dc0a403163cc,4)
  | 120 => (0x23315e8b803b95ff274c8b7900ddc55f9a33670ec00edfbe0a5de1e6c03768abe2ead56b7803b2de014036e49c01d8b8a8a7736d8600ec0f7447dabc6f0075fc984c33196a00baf84329168863005d70878a06b71be00eafc8846eabc81007563142d8957ec803aacda382b4a0f801d55b1896e5763200eaa9cccba33af0017503a427a0dc8d803a3a1117f46a4ac01d0f3c1cd4a35f400e8288ccedb3936007413b06eed95ed0039e6a1145aedea415cf1ff11734753802e7840487b63bbc017338e647a51c5601b97cde1a3fe471415cbaf2924746dc806e5d66885f63bf403728b9426e8dca5803941831a406456c01ca0588ae0d660600e4e88468be927b00726d94302ad3cf8039333736a0cbd7801c82c90ca753b2200e3e18c891e3af40771cee82f9ed4748038a62e3a6ac30a801c48ce8ab33678600e1c5c84b81b9db0070e032326c4ee980b852c816be2b8b415c06280caab388200e01ef85eb1a8cb006ee1d827c4dba6803753eb11d06ea6c01ba7ca890a5748e00dcec4cdb652cfa006e1e7e50a111ea00b69f4626378bdd005b411b1a4da698400d8667c461aba31006c25f673ee88490035f2f321648e8b00daec0e89055730200d70110dabd2cb2006b1c5663f59cb300356fe012236e49c01aa96099fd66bac00d4d1245542b1e9006a17d4319b4f198034ff8d21698e63005a5ee79a8ba64bc00d262e0c93338680168b75468c29a1d013435ee383548898019f4001c87a33fc00ce6050d1f5338a0067297a28b559f0803388391a076225c019b87f8ca912d3a0acdb790660193c500667dcc2dbed4fb803321e516d76a82401981551cd7a1f5c00caf294dccd27a20064edd62a34d8798032755612ac6dad40992b1c89d3368fa00c6d510d8d32c220063618272b98999003195641274ada1c018bc5e9b10a582c00c49fc04921b67b0061f6ee53b9023e00b0efe6243b8ca500d876c2913ec6c2802c32e244faeb34b0061965e228f5b9d80307b43199e62e8c01830021b286554400c15dd8c7cb366a046052ee43b11b2e00afdfd039c4c05b8017df440ae8b589e00be6600e443145e005f252c7358832a04af69fb324acd5a80179a548b8454bae00bc6fbc9986295c015e2bea627d9b35012f0a011109ad9740175ba2894fb691200ba4084d29b2fca005d00f86e8091c600ae0822179ea82bc016dc3198c3a6abc00b6acd05635aba1005a4fac2b83555e802d1b97111f6d5240167f43891f3684600b3f5305d12a2590059b13c2f5b4fa6802cc9352844867f00565cf51acf655ec00b28628cf2d30f2025942064d1d131e00ac56211526ab244016265918f0a683400b0ba8c464eb46b00585986725d85a3002c256114496bcc4015fe1088aeb68be00af2550578da919005773d628e5572f802b7d4612bcac99c015b8299881a687c00aca1045411ac150455e5c025a8d8e5802abe3314576b85c0154ec09a04a5dcc00aa0c145a9aa40f0054ddba2590d8cd802a51fa15546a92c01513478c90d08fa00a805a4d76b27ba005398042380595280a99bb11354abf1c0149b479986a60b400a4be58ddfb1ce6005246364ef10e2600a86ab6271e87bd005427d98932561ce00a0eb2059e6a2e3004ff5f22eb54e5f8027f3c418726414c013eb3c1195c5d580e9c3f58d6852646004d78ea49f913be00a4ca9623648b1b00524b380880b5fa20090ec0c61398a83004871f666da95f30023fb5a36fcc6b80051d92a88e7d5d36008e5064e1bb008a00471e3c4b7f117200a38a8c2706864d00514d2f89d2353d6008859708b8a2ba40343d678255555df802174fe17af63f24010b63088bf35ac600853588904a27dc01423b7e4627151600a0851c12a56aa7c00ff1328bf65094e007ef13c5d8a90bf003f4e322f44c646801f9a35277483db00cfc0ae9239447f802787c6c883a2a4c013c23062724d339801d7a57371b4418800eb8e48af6b370200758b248c4e275c0139dfc44f0702ca019cb6c1266f859700ce42889b93a1adc00719cbc540a9f410037a0ba6cc28a6b001b22841462a848400d61cc08cbb4eae0065ca7cd94b12960032c73e6a8e8d71001938e813d3681e400be5a412ea42998025f02f0d63315d2002dade466a5906b00165e6b161963d4400b21f009f173cee0a5836f084aa235c01286e5627c0ce3280141c7314b165b4400992a69105c4208024c7d88d105191a0025cb5664528fad0011b181125a677340085286194fa39bc0441d52c4ba99bed0020dede48d7077a018d42f9338f43d40044ffdc09973227a0026cfd44d298d530010602226b1c5d08287b721,205)
  | 126 => (0x115b374fa00e484e85472b50581f1fbac044f7ce9c03691ea26676ba2401b2b9a090ef71ab01d2d7989251b2b50065529e441b5bd680328ac80342bd4e2018c94294943290a00c20b0ca3cd9587005e98c84ff2ce47802c89750135bd200075e628948c5181200ae88c0621d157d0157296c06b3766a402503b7,15)
  | 127 => (0x6929146d01f6ec3c44f25e0780fb6b0b149e4df440bdabe701696f70505ed485484e4bd0906f5ea301193720840faef8717c4caaac07d4f8a088de79c603ea28186aeb07c501f502281130b276407a3d49256d6d30403d1b1180fa2f7f103e86b545ca92d8d01f42d7625889d6e80f9f744028f5ebd217ccae204219cd4b05e5e21c4cf139bd01f2a55a23559de481793cc319ae466cc07c96ad04f8aac8705e4b0f4aa008a7d01f1b2a80f8fb472c07866c117c9ca2b407c16e98d166213205e0456450f136c301efa6f208917b4241779dbe07bdba19e0bbbc100aa9a669603dd26a428e6cdc882ee7e9432b28d8b81772a4122a1ee5dc0bb87e28291ae77f01dc29c0a5879a8902ee081a49d3da3280f6f714152e4ce3407b78ae0a76e689a03db8b8ca4a69c4300ece9d02bd7983f817646cb05fcdc0da03b1f698c32245c603d8e7d86599194d01ec5a60338e89fa80f607ec1431cd73407b02f70b0de5e960dd66bc02952c39f80eb22c605827c2941755c11031f5debe03aa9af8954670aa03d4793c4701396301e9fac204777c67c174ec1814f54cb9407a61be90af572e201d1f8b05e1126fd01e80082279a9ac280f3fb64194b45ed4079fc3394ea71d2e03ce9f581b9cea2a82e736d404e1bbc541732db51171ce1c40b968c78d07e06ba03cb2cec663711f905e55e902c33969980f287ac02b05db020b93a3a14b73270601c9affc635b1ad702e4a32e49265931817222120901562a203905f6040a2c26105c765e4623d1c9501e2cb9e27069a4c817165751327cd4840b88a8880e3aee1903c3b994563b2e4902e1d5a4333986838170d998236a6d02c1f813f082482e1ff05bfb4ac8adeb51b00df83bc0464bab3c16ef9a709a150c1207741878af7255da03b9826c8de7b2c902dcae5824129a91836e312501cc5d58e037139f1326950be03b546ac9fb79db902da7aca2cd693b082ecd4fb0908d3a161760d970b0f2509a03b05f98170ae9f382d82e280f4baf4740ebd53803e45bfe2075c3c0131fb4e5201ade8a81188ee8682d6dc1210f26af9416b6cec093030bea0352cda8aec6501603a89510481f32a102d4398a4ae254e2816a116722d5ac4cc034eb51017f5e18705a68ea0517f2cff02d267044576d85d81e8d5fe1865c49440b4401893fcf2e5e0ba0d4d89d239d9302d066162ece8e3c8168125916984887c0b3f7e388f9a62aa039fb5a81df4db5a86cf786e302d8a7782e790181253cc174073a09d0bd5631ae059c211850f72b5301cca4cc024c7874c1660a9f12184bf24172efc70282ad0590597497c9c819c1b00cb78ae314482b78165bb85178345a54072181809d6e55da038e3ad04f072a9301c6c1a60419b6b2c1624d51172745d540710ba58bb22297e05882bf4568721f301c3bc1802587708c161d92f11224b7440b0b88f918b155520584cb9459f71b9301c1e5782f12880280e0680b11044b4040b014d981851d21d037bd56c550f210102bdc18203d4b582405ebf971186cad5c0af41cb82ea2b91f0576f1b8560b1de306ba48e022c29524815ce3de21f86a4ec02e40558b35a2cce0571c5bc9312a10700b8d2762d5089be80dc17f601473a6ea16e033110f4b5122016e292018ded6e082b703382e76838580daec05251c275cc06d4d9902d35b3390568dde41394ddf581b403024434537c8159f1102631a52bc12ceef3838a686450364e75c490b25fb01b23088072bb1314058e68525c76592402c3a8301966c6550b6174b41002df1080ae2d800614b0fc4156a730125ac86dc0aa442d88a26414e0545dac445d9202705a271c047c74c0580509854,162)
  | 133 => (0x1243c1e1100ee4eca309251fc40368b021936267c201a782201ce0e28e00b1d3204f23abb7804a0c23030c143181daa5f4,6)
  | 142 => (0x10f2d799a02ee3e3067bf19710076f6262a749ab0803a2f1b07e09986c03adb4482b31e3ed00d651f865c1138f00650a061414a093c0326ca905495bbf20183bf5821f4e2de01bcc274073b75f2805e37280888b868402e55c4241d2c4ec0172a5b130bf532200b63db491cfaf7f005a527a267597838027c546271d26d1401276050421a9017008c98ec5e770bc1003e52f04b9a4ded801cf383,19)
  | 143 => (0xa6189d7900f5d99e07a77c87c07a32351249ced7c03cd8ea11aeb736605e6b7d853bf35c303f2b12e316e918b807938c60110df0aa03c90948bd6e53fe01e4279829dccc0e82f2122814e1a655407902b119aec659c03c7ac1023adedb101e3c8041fcd683480f1b93649895aed8178afaa2a2da461407c4c068546d871905df89e05d492b1f00efb55a03cabd604177bb31016adec1a0bbb88b81492f36705dd50940c9cf8b580ee706454fdc16a8077344511edce8ec13b6bb30940a72f201dafe3462d120d100ed6a3e11c06f8ac0f67c851a63416bc1fb3adc80a12f51905d96b14618722ff00ec8722105c723d41764067233eadff40bb1f258a8ce66be01d8f800488b39a700ec6e0e31868fdb80761bc823d0eda7403af123891b672b201d7597898a6af3902ebaa1e0fc672ff4175a9592a4d60a4c0ba95fa8b8be549e01d47dac0dc8f69980e908fe32768c84807467241562cc47413a18ad050e9903305d0afd885c5b92302e819d024ea9bf38073d9a30a2d5074e039eb3c91ab36c2a03cd14a45209334100e66bf82e0f948c83f31b3503c9bd3fe13987e408b9a705201c9542c9c1da85f01e4561045cfdb1c83f229eb22562dc6403914df0c9ce2b8201c7ccc4440b383900e3cd6c31748db08071cc2b141accd9c038da99896866bd201c57f50676f008f00e132a006c8ba2dc17095cc13384d2c4038483b8c99227fe01c222381386f05c82e0eb06084c792d4170398319a2c269c037f0938cd5e095e01bc6c6c8598b64700de053a533441c4806e4b8212fc4ce4403700938ae6e566607b800a0974aaacd02db26d0299d9733806d33322521ab51c0b6993f0b01252be01b32f1c60551bc700d9726830a58c53806c2253146d4ba1c035cfbe0495a916f05ace5a85aa924a100d659a2521745e7816b16ab175e47dfc035528e89cda602e01aa8d6c8949b25702d494d22a0695a48069d6b0033dbc18e174eb490be5e362201a756c49709a80501d337d6504f4b9081699bdc22ca6c4240b4bb448906e63da07a438f44cd52fe700d1ffa6453ad80883678513172fc7534333a1670b8223d1e019cd4604ee52d5900ce20d4072976844166193512904bc3c032f197843f694ed05972f381506e6f780cb15043075875380653781071bb6d4203275d011fef52ee018b535c9201a75f02c4b40e5062c0fe81619f9511614b5e4030a1629197d54be05848234503d275700c0d7e42fdf83d880606b251150cb22402fed8081edecf0b037f6664533b240503bfa84c273693fa81df731e113bcb03c02f8bae12f9d3a22057ba5ec58631bf700bd9ba60edc66eb405e98f917bb4025c02ef24f8081dd4f70572dafc5d310b7100b959744e76c572815c0148134bc97c402df654126074132076f9a7c0d64e40181b3b9920780b101c0d91ce413fdc81241ec208d82fb9a7e3056008f04675254503ae034e42cad2b68156dc3604e6368960ab576681632c4f70359b658489d238900ac18fe47a34e9c8154a2901276c829c029d8df1219333ee054d5ca01782c80480a48e542ac686e480517b9c11914749c02740f20933235c20138ab4854730377009a82c406b9ab00c14d384d,142)
  | 149 => (0xb4b1623700ed7bb05db9ac0c00f3d9da29c95afc40397bef2a37444a403c642c0327edf3400dd4bcc179f6ba0015e59280d55b28f00abc09a,7)
  | 158 => (0x91f7bc28074cd3a12746fc5403a1da404f85d72e01cc8a00d1a5235301e3cdd45dd2aae281f10eb40ba7788dc036a81d026c3e5b601b3b81847fabb3100d8a5bc09277505805d16c012b66600c02e057d13156c79a035d49b0255ad65702a0148c877daec50047dcc4444ed6a2802257192228aad9400fe06813c130eb2007427181497568a802a607c2b1e42f5404fffa1,18)
  | 159 => (0x110978d380f70d620f38b60c417b57a42853e9ed417da7c70977e766e03ec656c07d17c7f81f631e42ec1969080fb0a0118aac933c07d5d3783c66d7d503ea8b84a5e19d6f00f4c20a075c7cb742fa4f9e18db48bac0bd227a018c1f4f305e8db549696b3c700f3aa8c2e1396f380f9b089162d4c5c407ca2a78c00a4f9e03e333988a18ba8502f1631223729d9880f83ac4061fbc3220bbf7a60a7ce697203df3e284e37382d02ef3ec0260c9c9380f79c631a41c364c0bbbd7e92b47663205ddb6fc49f139c901ee864c33e5899780f73be219c5c566407b84fb05056a1eb05dbab2864fb1bb101ed6f640aea7926c0f66e382a0aa3df403b15021302f5f8203d7143c64891b3901ea95aa31db8e8c80f51718215eae6b403a750c0522d801901d3097805c4f94582e8949e06c07b334173f0400430dd16a079cdbb83211d9d501cc6de4490b378f01e59276103570f04072c57b092e55df203961b70b902505203ca5c88681704d302e52d5449c2d8df8272938023066d8a4039343f047b5b32703c993ac281f418280e4aeb831fa8c9780f2501e1182cdf44078e903110b36e6e01c741c4184d6cb780e365f02f0d92728171978c04c45c4fe078a1000cf020a4605c4b8141caae69f80e1faa8078bb9d8c170deaf0809381060f845bb0a60260d203bf9d7049d1352901de55ce0ac8b6bfc0eee18105805b3de0b75ce38b49a4ffe03ba726424e1503384dd36084fbf4f98806e32a92961e2f140b716d70af4a559e03b86b401f555f1f80dba144120668e942ed937612e54cdbc076c36703efeb9cd05b035d85de7201901d8147a127e645ec2ebf246119acd0bc075eb040ad0a54a203af4efc0c1771f580d72234514cc9e4806b86df14d9cb364075986d94a1f03a605abe4c4575728a701d5b0e04dbcd164806a7edc18eb4327c07521a10438da86105a814d4588d267d05d3f7143241813080e9bf7b28c82370c0b4c26281006e42d07a4d3640d036fb984d1c2962a8594c880e8d58416484918c0b435d68a93a532a05a12e1c50512d0901d004ec24f69805816724af160f48d84072f54f9377d3ade01965cf84b252e4502caaa2e2f7a89c780e3ecdb064737eea071b7e88ae5a4482038c79045b5d1ac909c53b842aa591ed81624197061237dba0b0eec91156357da0786e2dc5bc118b701c33b0e45eed59280617c120126bb6b2070a10089d3a526a0584d1e01631619086c1fd7a2bac8fdc80e0c236064cb728e0b054280aa8644820381d7381ffec0b782bfff2008437318415f52b6139bc9edc06f93da0a2e64916057985744eaf268302bbd2f60ca86c5b415d91e21173ca82406e54de03229ae15056fd0248f4fa45302b7e2362e9f842480dbcd3f23d728fac06dc41508fe24eae03689c14843fa7f109b2ff3c06df702840d63852030a581020aa6ff409a4e3a32034a8a444593213f01a47b9224138d9c80cda7fa149dc351c066b460920a3227e0133e01405db5b658299995242bd4d8b81cc6796,134)
  | 165 => (0x878179d100e99f684e73b6708069aa9c8cf61479806f32e7,3)
  | 174 => (0x29f09b49803ae2bf09ae5694201cd6fa88da676b600e203600b5af9c48070578826ad9bca8035d86501bf5e232019bef000822f03100c6bd0814f8ef3e80613d0c12f3a6f0c02fe80113eccc96c017a935036f2cb2100b68b048c20b32d005b08b02144dae6c06d6e6e215e2d254016117400cf6e4cb00a3fd2c8b1ab04d01509c540db1b026c027be8d01525acfe00f0c8f0bb0e15060073e3940c5b6185802ca86c4bcbc7ed8015522a,21)
  | 175 => (0x792fc9082f6361a3174923e807ae35409ec5625207d564d129276bb201ea253c27ead6f782f411aa0d76b7c8417a01eb13e4ce26c03cd295091ca76d601e68b849588b48500f32d4403e8bdc7c27956d3014cdf0560fca05b0252dec1705e1bf28a9fb84ff00eef010118ab075c077656c04c95d41203bafed93d2351a605dcf77c4b9d392500ee79de32198f1d80773a970737dac8a1bb8fd19171b721e05dc29dc9afbad7303ee0df0305a927a8076c54922cd6e41c0bb5ece03cc5d0af03d920c0220761fe80ec7ba22b2398e18076332718bec7ed403af93401146f2ed05d7b3482970c31a82eba204471adb8381759f340a43d1eaa17acd33041cec67b05d4f220689b0a7500ea77a853f8c74981752d6a19f9c397403a7d6501c72ed3705d3a988a230a05d00e9c9c033d587b58074e33c048f3cfa60ba40228c056479601d16b149f7ea4e302e883262e3994b382741394175dc9f3c139f2348928a6f6a01ccb1f00666f87b82e641c40a2f78a7c1f2f5b0052f3c38a1f963f80120aeeb105c99e3421bedebb81e4af9433db815381f1665304cb3c2f60384de993471532a01c201d82646cc5080e04e722bec95e1806fb2090952b40a20b7c4f3024f1e10301bdb394131b6fe681de847a1310a39bc06e3f6e117acd654036fa281290d5b6a05b73b7c9a83a67503da273612096851c06cfd9c04923bb360b6563d8b71e491a01b26e940dfaf14b87d82846116ca9c7c06bede015c64a70c035f6168b8b2453a01af54200bcaf23480d77536231d9a05806b886e26e768e040b5c37688b0e684601adb5705d2b20d103d6d3ba059ab92243eb690b22a4eca1c035b1721265b599e05ab762057d9280300d592de4dd95148816aa4761519cad7403531c50a2925b4e07a79b2c221ad28782d36c8e320a840a8069b49406f13861a074d4461272d570a05a6552844d1331703d3049c3141883081e9699411d1cc98c034a97b0a09e5be601a53454637f09cd00d1c0004792d7318368caac079fb68f20b3e8808c68606ca019c24cc90aeabd302cd68f20ce9b0dec066a12318c9404ac0334f47934cb4192059a46ac05c4f0e182ccbf240389b80341659a3a1210cbe94032cd068b4da3f76019637744483309b00cb199e09e173f9c0652447121f4bc1c13267650b0de4426019330d8623b030b00c985ac47d4d57281646a2f01815bd9e0b21f53139d532720590474c59891fa300c807c20be5b0f8c163b1d4026dbb3be1f1403a829f2c8370588788c47652d8b00c43c282b2090e980615a3317bb4397c0f08eb08ae423f960f820e0c585b1d8b00c0595005a5b538c1602230022abad5202fd77509d524fc6017e4ca446db2aaf03bbdf2406bcb372415d4ed91756c2dac02e7bb682a01bdab05728fb817a0d61980b2279a0d6566544158ef6a0264394ea0ac41eb033169ee3056077c498a6917502af8044253e91e280576dde13ad47eac02b36e810a414966015776748865a37702abb61209e6abf84155354616204313402a90621222935de0151ce0489e2a09f02a75c7023f490be80537a6c234e675d40a982ff92ecb086e054588ec8fac9379009b342c0653aa7ec14be338,142)
  | 181 => (0xdfc765f0037bac516e56a842019b65703008dac600c8d8c45245ae308057894629d5d5bb00699aa861ce8c624073fc5f0995b5d81009cb31c4734aa5401bb3bf8058a72d20019f995,9)
  | 184 => (0x1ae8606b401dc43914fec319410ee08009a2231660276f06e47e91cbd023b708a234f8e9a811d65db9af4e668400ea23ac6a698c150074fc6471a091bb003a7c9d1857a9bb411d3c7611c5c739408e9db7c888e3bb60273fe1834fcc6b28039dc9811106f23401ced3e1905e773400e6649cdf0129fa0073242028855bc4803943c8339c4e3e801c9edf9a6126c3c00e45580c6633b9c017196dc67d39bff0038a477293a8779809c466d19352752400e211e468e8903b0370d3286b1f999500385e273505cd30801c0d2e0a51b6b8200df9e3cdaa72e6e006fc3486b3899550137d853334dce2f801be1e11c65e420c00dee5146a118423006f24d8635f9d6d00378a1a23f48dcd809bb9a00c9fd38a600dd364c64819d73006e64e434894640803728d6130a2e36c05b906009e056ee200dc455cc9bf39ba006e12a030e1516880368e801426ad8e401b46e60c2f546b200da31409ab22d3a026c75c6321b4e658035ef2032ec4e11801ae0278d20310e600d6a5985abaacc7006b4eb242b51d0501358ca1357bcc61801aad7898fbe72b400d551c04cb6b795006aa4c666789ba50034ff5c32cbce02801a7d0b0cc8f2a560ad32bacd9df2d1a006966382cc156a880346c4a3916469000da06be1888e72c404d01610d381329a0067ca9426095b7f8033d0321954a5c04019e62a1b86e530400cf30d84419b94500678b4c2f19530f803333de35a1cbe3801998d20a82d632a00cc16c89b122a4a0265afc0642c9be10032c13315f26b6ac019226e8b27d581a00c8f010dcb32734056381b471c78cc30031b117385dc79f8018c32109d0168a606c567104bc2b58f006248da27045a2d82b0fbfa110cade84018739e115fc6b0c04c226a49da624aa0260f2827303871c00b05952370e49af80182bfc8a5d5606e00be04d462da9899005ed4a249dd17bb002f5b4226ab89fd801798f98975368d600bcba70e3711686005e5bee275d5963802f10c9350dcbae00576fd798b5e6c3408baf99ccce9337e005d465042551b1d022ea02b24f98bb280974a398a297616206b991605529ad75005c90166bc49587002e460d299a80ae80971d6e1184c673400b8de3c5775ab17005c6b0e6b249611002df3d812d0acf3c016f3638961b67c200b77bf04686b55b005b9fbc28d8d801802dccf03187cd5a8016dffe9b822493408b6322ca12a1a96025ad42e64f49a01002d54f0296182498096a76c19082690c00b4ef7047e9b495005a50946c0094d3002d1bde32e04cca801684e188b036a1a00b3b038a2a215ba0459b7606cf0937d002caa6e3337cc8e80164c131c192350400b24658e4810d660258e4b62f22cfdc802c5c35221e8cfa80162d8c0c5eb271200b09e205efe9dcd0057cae0494516e5012b802135f44a1280158b4d1bec236cc00a9ff20e4270a480554fdce6e71902200aa57d2370dc85380151ab68bc653afe00a85c4cddc91e4e0054257a648f991d002a04621806661ec014c82010884666c00a62d14d97f248a005259a231fd416c80289410185024ccc05427fd0ab11510a0aa093a4de871a68015009042f3fcd1982a7cacb13976b73c0139e4b190b260fc009badbc5f359749004dd1986ed08d830026d80a1129ac4140131c551bbde32ac00981f30c9a92f5e004bf24c28c5552b8025a025189e61314012bf7d9b77e3a8c0095ca00504aab17004a9c3a24b8d771802522df167d67fa40127bfd88b135faa0492d39055cea5230048d18e2842d51c802462af1273ab6f4011d8a909883581a008c0e20509ea90d0045ec7626cfd59682a2ed71383241f0801143d51c222090c0089f3c4c6c72da20043f1be7010846b00217a6d32044b2680108edd88bd5586e007e8f34461aab59003d0c3229d6d0c0801da3c033ee494c800eabca13a8c16f4047359485df6801500381c722a5f4f46801c07f41147aa5cc00dd4e59af4e30e4006b4708d04f224a00355d7068a89065001a2b5a1214a9b0400cd0c51b63e0d14005e9ddc8cea223a022f0808624f92db0016e34b1154a950400b49030a5cb35f2085a1b18544398c9032cdc54254750de801544a032c448058009f4e00a91d263a004ba77c44e29c8f001afa84647689420187d8b0,188)
  | 190 => (0x13335634e00ec06f4a4e99f350073971603e7bde2c039ba6f292ba750c01bb6aa83311dda500da850043e7bac681ece84446b2dba380355a1025d7abf4c01a66c710db5724e00d2054c24b757ad8065c5e632f0c523406e7e020966b1f62016938001e75df3706aaa588176765a2804e7e720c1a715740251aba263d683dc012392a0245bc6d60577b5d8092ce6d980346d2a2abb4d34c0594ba4,19)
  | 191 => (0x1940482ec07dc3b91570309a601ee0cac210ae81b81f6813628ae9c2180fae16404a5bddde0bd6f5190dc5792201eb316c4fab392f02f5877c13ebac04c17aa17709e25632e03d39ff8b7725d9603e8eac44a8f3b2902f457260cc0789ac07a294a18af4900c07cfcae0a176701a03e7581c07b37bad81f300240abeba2fc0794a0c2760eaed40bc88d7021eeeead05e35f641598f3f181f177904cc857fc817861d702e1de5f603be5dc8188ef20d05de1694657b1b2d01eee0c04ec1d5358177559915084d0ec07ba4bc0a59e6a460ddcb2546097256702ee19100362bd464176fe9617244ad9407b76541483f3c2e05dbb264281f50ee82ed91f22c4b97f580f6c5cf217cae98403b2dac099c2701205d8fac44adf38a501eba7b624119cb180f5869714a54cfcc07a7a9c0c336431a03d384f45dd327a905e8bf9c4d95d59e817447d701665e49e0ba029c0979e6e7603d014a406f0f8be82e7a1e82fb7923d80f3abdd11324e2ac079721b9467d375a01cb23f45cdb279301e4fb2805827b5141726f1b167fcacec07928ef0c25e3f8a03c8b9ac62db1bed01e44d40048dbb9540f2249328306822c1f90a42892066e2a0dc7c8f81962eb6b82e3314e298a98a980f1648121446df0c038b17d8cad225aa03c51af40cd8f52280e28b042ee4928580f129f816af4a4f407874ef02e51da9b01c35084a64a8d5700e132d62a94976580f03458029bdd61a078157480d59ed6503c08e5810c0f20284dfb2944417daf3816f7de207305948e037b1ef11e51653e05bce0a065330f0905dd8d665318c26e806df477096231a9a1765bd312a5d57fa01b104ac0713741980d7f3e22b00956d80ebd3bd129a4cb54075e14688892691603aed7d017a368a281d685520f5a6eb6c16afede01225d03e0757ee81186562ca09ab1640a4e2827100d53774032fb98ac06a0b1e12bf4c5f407505260c6ae1b9603a800e023d34ade84d3e86a2db3911a80e9bf97065e593e20b4d14b0a94a551a03a66f64604b17d301d2ea1e2253997c81694602155bca5741b48ba78c7c20eca03a454549c869f3b00d155e62aad948680e8951d16edc82341b447c60b2aa486603a21ce80687721181d100a0054a784d40e868e017bcc665c17415350090de46911a01d80544d29a301cfeee0282b95e580e64f38112e4c41c0b320940b972380e05983840229d45c080cbeb062f8d8af980e5c37907bc5565e0729a2289b26594603938f4810b6e9a882c7b0ea294893d280e3547224236a50403193bd89ad2566a038b28308833ad4502c43ece0609b5b940e20d24237aaa924030feb082072cf8f0583cce85bc3162102bf78ee0d9dab66c2df4c7e266c6687402fa4668a2424b36037d0f84182cdc7281bdd0b609b9713640de55df21f86a83402ec8f788cf6549e057520309be8918102ba40fe4ce4cb5a805cd63c01545a8fe0ae62e58b8ee1a660d702d2814b2de2f80b7400229b68f9180daf0de12d6497d406d448c81addc86701687650970e988300b400544a71cd0a815843ca2583e5e1c0abedbf0b66a05a6035d06bc146cd80a82ac228a2be7803d80d1b7b7113d4743c0a6fb188921e342e0534ccc4133947008198a0fc08d365adc04bc087,144)
  | 197 => (0x2297ddaa0077d66c11916eb6e01badb78bdcd4d1900d43ae054cdb20b80695002b3b603d480717b641578abbd8038b66e040dfbc1e00bbfc645446ad4c8059d1540c5dae1f001f93a3,9)
  | 206 => (0x9ca56c500fdb0d804d31b20d00e15ad44703ba7680ede256261bdb0f40726d861322cd704019084480d55ef3900c6d8445f0723370062ebd04e31d3b281316f0d1807480c4018359f8a9565b3e00b779d0209d5c4b805b7fda0de2727ec02d79d910d5acee6075136f94741187200a7ff3c14f8e7a6804c9e3409c2643ec00d0820,16)
  | 207 => (0x6cedc0e60bdc16f9128d77fe05ebb9946145275f00f59e722f1c95e4807a7fd40772bb13e0bd351a81ae2f3b903e7d54015caf47881f3b7a626559d0681f9ab6d037abe59e07cc53c953431c1205e4f3e84d59397700f254384b4559aa81790cb20791da69a03be09d815caf36701deed945cc52b9f00ef315e2b7d98ff80778f401807c9a6403bc29d82ef6e2f305dde7ec232160db82eedea23429888880775d630766ba8fe0bba3808b7e658e201dd15b05d592a7503ee296c33ea89608077138f25802ca1c03b825e0b65a5a6201dbf4f05a012e8700ede998316e906e81f6db9a16f54b0fc03b65eb8a2026c3201db0d242402de1081ed4b5832498e5181f69dab16cccb33c03b3ecf04765bd0901d980d009aef95f80ecb96032e58c6f80764cc005ecbc1e20bb213f83f1dccd705d8bdbc90a9b5f102ec476e5269cd958075e9ba15b74c3f40faeaa381a2eef4503d6df7462a11ff900eae4940b0778b5c1755da1274caa54c0baa94e8ba92522e01d4b9d804af79dd82ea0238149460fd4175004a04a83ceca0ba4d3791ebd6b9205d254401bbd6aaf81e907e84c51d72280746bfd0764d9f5603a104293999515601cf0a0c0b21775b82e7818e31968e778073bf4b04743ce8a0b9c9dc01196efbd03ccc0701031747088e654ce117f6e27c072cb36186f47bbc03942dc008f9f0c519c9500c0a62f6cb80e491ae239a9be08072318504725ca720b8f46709b366a4201c78e5c58db2c2d03e398c6023e7bb340f095e613444d21c038392a88a0e6d1201bd0a1862171a6900de6dd804e07a49416e28560188dd61a076f89e899c265f201b71f184ae333af00dae1e042365ab5806d327a13aacc36c136025c0c3622eb201aff558074cf3e587d7801804e1798840ebb87d2623e9f24035ca990498a924105ae37184651340700d7151a2d9f9203806b7aac1140cd044035924a03bb6bd3305a9f2701cdf600d82d434940a3b7571c169d3eb091eb0b5e074db2a0a7ba566201a5e98c6163145100d290d00e6d6f4041688e23024dbc4220341c1703dedb239059f41a4a2578daf00cf8faa26d997488067bf11262fa90dc0b3d01f83a8ab941059e50788c49af1102cea98e2db48faa81e6d15a15ebc90140f2e67b135533f1e05971aec12f368c981ca6e7623cd97c08065113a01ea5ba5e031e05c9247b507a058ec8886109078108c5fa282d3f8e3d81e29ced03105ae620f131ea9136559660588a1880f12e92480c318ee4497561c8161310016b3c677413074ab91323573205823dd44ef1286700c0f6b824a2958f805fbd1b111dcb22402fce7f8b26a34a6077abc309045a5db02bd547c2880928d81de8c5c0574b7e9e0af45020ac0a3e7e0179a0985b51138700ba8d8203157517c15cfebe277921dc412e651002a9abc710571cd2897899a7102b8792003d4b417c1db11170304d965a06d50f08af1627c2015dfb68544d19ef00aec65a25e9915780572a4d21a4a93e406b5abb8afb213d2014d3a1c5755079f00a3d6c829708a1380517bc514ca43e240279f208a75a071e01312ef84e3b12210096ed5a271e870e81c9729a,140)
  | 213 => (0x4390bd7b8076ebfc2cafd8324038b5b242270ddc40792bfc00640edd202bdaab023f7c6d301524f7246c491848058e773,6)
  | 222 => (0x4eebd9fe01d491591873751e00e8ffd8a9518ea900716aaa450cdd3880388d9b082a3909601adf9f886a374b503d6327ca5b995b10067a67808eeb724402b719725846a95c0159d5f8183edda5009b6368172b6476804b19225102c45a80255af01702658fa03025eb834229da90062af2899fa8d35002fa18842a952be8016d818,16)
  | 223 => (0x47cedcd6807b98aa14504e2bc07dc0d909406781203edcb045165386701f652e810267497407b19ed1a9ec33ac17d80380b32a632605eb67c42a8b4c0a85f5a8202e21974480facbe12ab36260c03d553d8c176502605ea4830558b351901f51c7a33788d52817a7b3211664f27c07d332b0a12a70d60be94f8460d5279901f45ede22379e5880fa2b0a1643cc63c07cffd70af0265e203e73e4c44493c8101f38b94312c923e82f9abe42848a9a4c03cc7970cdfa327a05e5d2509900b0fb02f20a4423689dc780f8e09c080d39da603c578c01be6f1bb0be26ed06a27080b02f112a642545dae8177bd980a0c5485e0bbcc570927e744a05ddfc4c498539f901eeb0920d7ab6d640f74e4425352ce5c0bb92988c87a3c1203dc88942466dd6c80eddf0a04467cfd40f6ced32709eaf340bb5fad8323ede5b01d9ff98a7e1917f07ecfa2c09d8ba07c0f67785295a667fc03b26418bdce4ed605d87b0062a71fd502eab6cc02887cfcc175517f19e5c428407aa6768b0f25e0203d4f304659717c101e9f1ec4210dcec8074d1ea25806c3e403a4dac151db07c601d2543ca674942902e920281445641640f46878212d2e5dc0ba24f88c8de348a05d10e74a4799a1d03e875a633118a5480f41ea41372cd7cc0b9b606041cac2f903cd59002268dde182e5e6ce2bb9973d82f2f0e227b2a939403972c21399f4fea05cb8a94284ec07081e58cce29a698ce81721a14030bbd7be0790bc0092926dfe03c7cff846a737bf01e3e11223779bc780f1bba001173df8a0b8b256038f6ce1b03c4b80415e96eaf82e21de6269c9a5f80f0ef4f070059c620b8320b9388b4cea01c057f026514b4882dfbe0c0c757522416f510d23d4aca1c0f79d2102caad9e101bc91485a8927ff01ddff54334f811880eeafeb14cccbcdc0772cec04c568cd50bb8af502344d4f281db743c0722b915c16db1452987610cc036d65989cb663e605b5b15c09d8f40e82dabe7a2e31916b80ec25b4014a3d2860b60e7c8acf6550e03b0351414516c9480d7e7cc04fe7981416bc5f605a4ba88e175d5a684a8686fb05ae53348964b31902d71b4e10f86aeec06b77f9193ec1a64075b54704945924705acfdf41d75601b82d6737e26d2984c80eab85001153ccf6074ce278abba526e03a5eab4a17f943b02d2ec1846415826806957d012774c5dc074a2ad80c2de54f03a500185b1f221101d23d0445c058328168ba7d06c2586e20744dfb0b49a45ae03a2546c4599320101d01876455158268067fca5283c24e84073f69e121b7590e059f7080542f299101cf742a04007890c0e7b7bd16b3484f40b3dab2941eb258a019dce2492c4aaa702cedd58289695f480e7587701455c63e03397d791dd35abe019c747004c7711182ccaaf6071176a4406648d308953230a07303f388ad661320397470c0dbf6c8982c9cc2823b7979880e4862e1880c0024072133090ef15c66058c5fe054b1240f01c363ec2d418dab80e1a4d61335caa7c070c48f9258f4b1a0584363051c9261f01c12eba0365760bc25fd17e02853a86a0af6fed0ba761ff2037abf744fe1262709bd4304091e71ef405e7f2c2526e7e640ae6f7d821a9c4ed016da4244795274d02b3dc382aa68dab80d9dba701c059c620acb53980ca6ce9b05658b904b07248b02b154c24b004bf682d812ae0291d905602bd2ae835598efb0b5c73fc1778cf1681a98bde084c6bd8c151611b111ec801c06853cc81039bcc50541edac93998ac3039ba0e60725aa42c14cf711,157)
  | 229 => (0x2f4ad5f9c03b69dc69a385f9c03bb083a919470b201d018e049dbb46f805bfe963033c73bc0241575,5)
  | 238 => (0x6c55c19201dc1a38c4764c0604ecc5741ceeed978075466e14996939c03a5c241691cc06c01cde4409492758a00e516d09554b459007211c403207d4b4036daf40046be5a8039c5a091ae16c3600cd8a38680105b50065098e04f5ba82c02f0031097130daa0166131092d6678600b28abc5f299d6e81d7c3004617d87d802a203e06dd3836a014360b92a4f4f86009ac00855aba07a81be5032237495b2801eea57,20)
  | 239 => (0x937b846203dcc458d5c20e6207e90ed01e0b6bd185f46b0c0b18ba1bc079fe6322ffae9ec0bcf75f02cf5e79701e6d5e446093c2500f351ae30c392cf81f93e1511efcedac03c84ff09212760a01e3e92829694d4f80f0b77808edbb1ac077e14615514ce7403be16e81885f24701ded7a81c5b6c3182ef49d82f1c94af81f74993023f5e86207ba17283562dbc705dcabd044713b1103ee42685163508e8176ec9617254ad7403b747a01456f2fd05db86488c0ab8bf02edb0be22779d5580768a712181ee98c03b336d0a18e6bca01d8b940a1d9a24302ec4bac0212bd44417612082177ae8bc07afc72896f2708207d63c1006def99382ea8b5046505bc881f53a0e169e4b31403a9bd382155eab105d4957c2538d87180e94312347481fd80748c801120ce5cc03a1a3f116956f0205d07a8c20c4e26e82e828c42e77945a80740d7808ddb722e17a047a9176b6e4603cf24206109216500e70eb2128d6ba441737e6202cdddcaa079bdc1913476f2201cc96ec4ce7360500e5986632cd8a1381f289df26efaa46c0b93a4582415e58103c9ac988796b79302e41d2e5296ca2082f19a93240a6cc9c07885fa81759eadb01c371fc4b13357703e0fe322a0c97cd8070087206f339c260b7fb1c8233ee2ed01bfba6c1ebce24e81dfd41222149b7d806fc5dc033bdd066037d1f310ebb6c6e05be7be84fc3322d00de33c62aab969d806e324a25276b694076eacc14a3d18ca05b5d498655b0ad104dadf0c2a3596a8826d1d8d2970e143c0367b8e88cc6699a01b358080cd1723c82d922164975d71281ec7503079e37d360b629d19490b19a205b0fe648656b46701d852be32678555806c1e330946b21520360dc092ff351ae03b0174ca44c8d7f00d80ad40860b799c16b959e187fc54ac0358f1a01f51df3b05ac5a1c4b9731bb00d5ae24316888b5806a9eff14eccb0b40354f3c127e757da07aa594c63cd0c7300d4f2fe1112a995c06a2d44013adcd060b4e71d148630dea05a6c520222f513281d2475227ae97398069165c08d452c0e0b46fe00c7220416019e61c8085d6fff85cc5e500c5cb0e5c164f275013cbc0020b262518c33e12aa0192bd7844e92fdb00c912ea0f73aa3d40e465991825c2dec0319ffe088025d12098959b84ec7299b00c3be084e1ccbee8161cadc126acb174030d61403955ad310586a290594d1d2d00c29be00c8faead41612f780739b5392170764413edf1342078151c85d85105d00bed47e28fe9226805eb39c153f482cc02f3c820931a512601724b388700a99500b918f4096eb087c15c32e3131bc982c02db8e9125534066056c557053951e1d00b44dc423a993bb81da0315235fa8fec0acf58f0abb6348e0766dd488403a80f00b32746220b93e280593c460397b87b20ac37a811ccb42e2055fcd8c040765f282ae039c2a708c048256a648,128)
  | 245 => (0x103a702000312b690701d9c70058396e884e16e6700bf31204852b3108055d0c80e8a265e801cf5ce,5)
  | 248 => (0xc4853d6e007733aa2b9cda26803b988b3238cf1d801dcaf18b9a35cca00ee57285209b83d00772b58756a85ff013b93ea18d7a90d401dc9cd0ca1b415200ee47ec4a32bc09007721802c555978803b8f671361aeacc01dc6f08d6a90ef20aee2de85f65aae1007710a06a359b47003b880019b966ffc01dc34e8be3b568e00ee13e4c7ab3cc2007708da2cdb58ee833b82ec122baf1ec01dc14199b4a753c00ee052047cdbcb70077007475398723003b7e693718cbb6829dbe949c96642b400eddfdcd5d3356a0076ed3c337b4dde803b76801a6d6483c01dbac81bab65b4002edd2084465bd5f0076e88c26ff5d35813b71533ab9c2c5015db7f80b3db632e04edba5cc48d3d560076dc206aed9aaf003b6d84311b4f56801db6608d49b1dee00edafd0468dbcf70076d4b426e75d3d803b64d81adde12cc15db1b088d8579ce00ed87bcc7993cb40176c28a30d8d38d803b5ee311976f3e401dad648d703071614ed6ae847dabc9f0076b22c621e9eab003b581733f14e5c801daaa399b16752400ed54e06255a5ef0076a4d02b88da22803b519b188a698f401da8879be8655d400ed434cd55b35b200769a6222ef5e85803b4c8c121e6f1b401da5d30c07352e600ed2e346b1a88df0076942c34c0c955803b47dc1814aa52401da3d79ad9a68f400ed18a446c4bcd7017688b02d5d584f803b435933e6ce5f801da0d30d333246600ed0440cedb39de00766fd8715192a5003b37831140af49c09d9b9c0d48d1d5a00ecdcb8445abd3f0a766ccc2608dd92803b357616d8abf6401d9a7f1c786462c00eccd2cced539de007664b675b981c5003b30c61a6d6464401d97b688f0f793a0aecb63461f9a6730076571e2f7355a9803b2a9f12a56eebc01d94580995f75b60aec9d986a708d850576483c3124d2ee803b235b3a26c584811d91718a9d56be200ec8a2461c2a6c700763900753e868d003b18a21465ae0f401d8ad28a0d571e200ec54b4c4dd3d1a007625a071a991eb003b0f42143a6e28c01d87830b41b626e00ec3970dbfd2f0a00761ae22ad6daa4803b0c9f323b4f0a801d861b0b3cb62be00ec2c2859dbb169057614e86a929ad9053b07ea143bae26c01d83141c0b652100aec15a86282a5590a760a70349ec9ac853b01d238df48dd801d80a08a6f36dda00ebf5c8d12338760075f95e23c2de40803af77831574f3d801d7b87993a677ac00ebd5e8cf7539680575ead628b0dc25803af4581585ad38c01d79820aabb6af200ebc4546b63828f0175dd98709293d7003aee63142dee2b415d762b1a35a702c00eba7f858f6b23d0075d16828c8dc12803ae602310f4f46801d72a70cd4d37da00eb78dc5919b2130075bb42271edcfc803ad996312d4f40801d6c879a4766f600aeb5d5c4d79ba530075a6c063ae9e3b003acfd736fccbba809d667e9d4561cbc00eb2b0c4a36bb9d007592ca2304de5e803ac8203a62c467809d64011ce2a352414eb166c65509f3b037580aa28b75c12803abfba39054880015d5fba0a5b36e6614eae2dc5c1daea700756afc738a8d3f053ab506113c6f39401d5a089b8965cdc00eacb305c2aae910a755d822dd0579a80baac00161faca2c01d55088b7475e5e0aeaa1f0de392be4057549f07492899402baa2fa3ad34066821d51758a6036e1600ea82c4da3330c600753d2a730e8e8b003a9cf112a6aed8401d4d7218d3a790c00ea68e8458ebcbb00752f8866f69cfb003a8d4c162b6c92401d45278a3636fb600ea1f1456f0b3e501750bd42784dcb1803a85db1303eeb141dd41d598f32787812ea007463eda2170074fdc4285adc37803a7c85194167e8401d3b229cd7636700ae9cff053eeb6450074ddc6654e9da3003a6a7e393947f800dd34dd8954b768214e9a5484fcdb8e90074d1be6b8e99d5003a667d3a62c438801d315499d56730006e988d8cd893a0c0174beb833d94c14813a5dd638714988801d2dbf1885279a80ae96b64cdc339ea0074a6762388de22803a515b3436ce1000dd288f98dca789c00e93b94dfdb2940037498de299e5b5782ba499f1918283ac15d24640b8355cbe00e91e486aaa896f04748e4834f54757803a460c12cc6ebec01d228e0bc7d572a00e90cf0c7053c400574852e2bb0d9aa803a413932614ee3801d20018c8e3417600e8f850c5ad3c8600747c1e708d9397013a3bf83a9ec2b4015d1c419b2e6629400e8cbc8d2e536de00746350287edc0c803a312132ddceb5025d18111cd3a367404e8b41cd51d35360074578e354b44de803a2929126f2edbc0dd13e59d32a207c00e89f045199b7b300744f282418ddf2803a2677198e270f415d0e2a097b5754200e865c0eaf5052e00742b88220e5e5784ba12d135154d70005d07b08c2ad4d4600e83a006115a70f00741562748d8927003a09851985a720c01d04958c8b7416e02e81fc04a7dbb19007404fa6d0a983f003a00251808ea2441dcff228ac93683a00e7d3946110a7050573e89e2f2cd5998039f17a1991e6f8c15cf8a189a1d740a00e7b3785e52ab370a73d818243addd78039e4f5382ac9e8801cf24d8962b75a200e7914069d88e3d0373c6de69de9b0b0039e1f316e82baac15cf0de1d3261f7400e7827cd38d36360073ba543052d3cf8039d5aa121b6eea401ceac61cb9a3a1400e751084595bc510073a370256b5d6e8039cf38135b6e72401ce7768d51511e200e736c8eaf30316047396782378de028239cb1e159eecf5c15ce4a69a1b66fe400e721744552bc5700738c642feb546e8039c47033e14e2c801ce0239b01664c400e6e8e4685295090473721a34bcc7f68039b7aa32954ebf801cdb2888fdd777600e6d8cce8a713b405736bd0272edca38039b5a7331f4e89801cda4f0ba7b590e00e6caa8c59b3c3e00735fb4647b9db602b9aeef3aaac1c6015cd6f0994ea75dc00e6b68068fc922f017353342d3cd7e98039a3dc1142af14401cd1c88c63d45ea00e68b384ae5babf0073448e29fd5ae080399f0e12afaeb2c01ccef8897c574b200e66f18df63296a00732b0230d752cd80398c4e34f2cd76015cc56b896e374f600e61dd8cccd39ea00730e106e6196830039865412b66eacc01cc20d0b60b5e3e00e60b7cd3ab35e80972ff882a18dac280397f88317d4f04801cbed40a0e3700a00e5ef4845fcbc0f0372f5b0257d5d508039799d14a1adacc01cbcc49b5265f3400e5e494c4db3c420072f13c63459df7003974c0320ecee0801cb9520af9564de00e5b92446cebbdb0072dab225ec5d2181b96c4b3884c931801cb4c78d1a324f600e59cdcea5d091a0272c1122f1cd57983395f12111baf11401caf639c87640b006e576a85916b11d0072b7582242de1f803959ea111b2f10405cab588ab2b689e00e53eccd6b7335403729412239addd78039484711306f0ac01ca2d71d3061d9400e51294572eb2e50072883c6bb99953003943fb163aec4e415ca1d30add3664600e50e48cbdd3a26007275b862fa9df700393a2813f8ee0c40dc9cc188a3d782a00e4e42c5f01a9b50072719e27fd5c10853936c2113baf06c01c9a9e0c3934a3a00e4c884ce8338ea067263c032dbce4682b931313242cec8801c987a9a9ea697c00e4c21c4d89b96300725dee3081533c80392dbc39fec55f801c959409ac772e202e4a07060c6a6d300723e2c24a15d8380391eda36254c5c03dc8f6a8a5596cc20ae4686cddc92b5c037232ce6add9a070039187711bdaee8c01c8b0098a9a77f400e456244785bb7f007227703516c4db8039113336194c67801c881a18e1a773400e43c5c695d8f2700721e10719a911f00390e63186da947401c85068d0db271200e426cc6706989300720ed46bca992f0039044f155c6d0ec01c7f500bf3d512a00e3e70ccc8d39b60a71f1a62bc7592d8038f60339094808801c7abe1963a749400e3c9fcdc752d000371e4e024475d928038f2071a1224fcc15c76f68ae0d65a600e3b700eaad005a0471d4aa6bfa98f90038e9a61475edb4c05c74b50b9df58b612e3a56c4afcba4f0571caa023255dd78038e5231a2c6489409c723f1d19a234c00e38dfcca1b3a9e0071c1b8700293ef0038df921223aec6c01c6fc69d23a203400e37dd04a52ba890671bc5432a94e9b8038dda33132cefc801c6ec50d2ad1dba04e368f44a95ba6f0071b43464d59d6000b8da0119e5259e415c6c720c4b5477e00e361c44492bbf70071acbe635d9dc70038d56f1128eefc425c68d01be7a521400e33dd44c2db9c900719dbe666a9cc000b8ce4919616728401c66ac9bd96536400e32e98530ab5f10071965c286b5bb18038cade1148aef6401c64f20b93f595602e31c8c4c85b99f00718e1e2d64d7718038c5d91339ae5cc01c628108beb775e00e31264d6f332ca007186e42d67576d8138c2821a21e4a8c15c61398c9ab3ca200e30918ea050a0e00718306678c9c2e02b8c12e3318ce6a809c6003189ca77bc00e2ffe0d9553072007172f874e385e600b8b76f16556c1bc01c5ade192ca758400e2cfe8d35d35a60071603833334d068038af4a363f4c31801c575a0caf7392e0ae2b47c614da5890071584062cd9dd90038a97d3a96c187801c52c80d28f1d7a0ae29370dbeb2d72007140d069e99aa30038a03b34ef4d55801c4fd79d1ae21e802e273184854bb07037138186be298f700389bd1166d2bfe415c4dd48b84f5a4602e26a6c4b51ba05007133ce2f02555482b898251954a73a401c4b661990a730400e24a004faab7f10071224e29075b3d803890d213eaadfbc01c46d41a2f66db002e22f846741972b007116647543809e02b88ad838a348c5801c45121904a76100ae21648491ababf007106ce31f55018803880d3126aaea3c01c3ff18b4935e8600e1fb18d0e7372c0570fad0320d4fdf80387af71a49a3c4c29c3d1a097ad737a00e1dfac52c4b5e90f70eeb425845d0682b8759315ee2c7740dc376398a5a774c04e1b838c48b3bbe0070d33e2e7f55f58038686e14682daac0dc34050956d744600e1968c4f32b8170070bfde34a746fd80385fb83544cd09811c2f709d3da132c00e176e8518ab6b10070b43023a0dd958038589213e26df8c01c2c418995572a200e1606844aabbaf0070ad6462b59dc7003855e032254eb3801c2a96098cd72da00e1542449c6ba6d0070a5802436dd6b803850b8191767be401c28549d4460e9400e1422c4606bb6d0070a04467db9be202b84f0518746911411c25b6889e177360ae11a54ea5d037a04708b2c667d9c910038449213ffade5401c21f90a39b6cee00e104b0e05526d805707cc230c6d25b80383e3412906e8d401c1cd8889eb772200e0d56cd9732ffa0070689a2846db9b823832b811ccaec5c01c166b9abba66b400e08fd0671a971f0070460834dfc52580b81ef917bb6a3dc01c0e559b04e62780ae06bb8cbfb39720070183665ba9cd401b80b191477ad92c01c04ad094bd741600e00060cbf9396c036fffb87005938f0037fea131194ee200dbfd3218876771c00dfe8dcca033a26006fedac2568dced8037f550134fae35401bf96308c25766e00dfc244c9ab3a40056fe05072268f5d0037ee7512cd6e6c401bf7291cf66294c00dfa69ce13b2502006fd0d83174d0e18037e641333d4e3b801bf1841a2ca6d0400df83d846d0bb05056fc1ba65ee9cb30037e03838dd4823801bec6b0a75f69ca0adf4e90557eb375006f9e9262959da802b7cdb4348ecd78801be01d0d46b046200defff8477dbac7006f77dc23ecdd568037b85131354ed4801bdb311aa26677400debe1c4e1ab8410a6f577022d75d928037aa8c1181aec4c01bd4bf0c2fd489600de8e4c5119b68d026f44a662b29d970037a1bf13ebadd9401bd0c30bd45520e00de838450a1b6d5006f3dc6319cd06980379be6326d4e83801bcd9909d0b700200de62f0c8453a7e006f30d82a76d9e48037969118bce858405bcaa38c1154bde00de4cac6a1e82eb006f24762626dc8480378ee415adac8f401bc7451d29a17f400de2f244f41b795006f16c0737a8b61003784df15cf6c6e401bc11e0b2e15f0a06de071048e5ba41006efe7e72958e07003777ec31b8ceb1801bba571d41606fc00ddb6ac47b7ba8d056edaa26f3e948b00376c7f395946d7829bb48c88983765600dda158cfa3374a006ecf262e14d6218037653b15ebac4ec01bb28e8c8f93b620add81f064f69c7d006ec0bc6d7296e400b75a3735654cc600dbac498be1b505200dd561cd69b322e006ea01e221add9880374c3635b2cc80005ba6139a67a69cc00dd277848ecba21056e923667659bd700374790189aa88bc01ba2e21c89a3c0c00dd0e64d71b31b0036e849e69819a830037398037d8c9e2801b9b2d9a3066c1400dcd8a44d1db879006e696e26c9dc1f82b7312415ea6c47401b97cf1a3f66b6400dc9c7c4969b9e3006e406074fc810e01b71f72119aaeac411b8e0d9b6ba5a1408dc607c4613bac1056e2f302d2f571a8037170215116cffc01b8aeb09873719a00dc535c6729955d006e1dd862fa9d6100370dcf14252da1c15b86220ce432aea00dc2da05e52a909046e163a64f29cd700370aff31f2ce94811b85781ba76551c00dbfbdcca55397e006df6d22e90d5558036f71317e4a9c2401b7ab78b64d5a6600dbd418693d8ab9066de48a25b55c878036f1551723aad9401b7418997f2719806db8940d26d353a006dc0ae6a5699c50036dd0036f54b10811b68069c4b643bc0cdb3a9445e5baa1006d97142502dcbf8036caa4153eaccfc01b64b70921573a200db2374543bb3d7056d90de24f75cc28136c71633d2cdc7811b635689a7d705600db1a78d56332e6026d8b7a70b691d30036c5813292ce58819b61830b5ab5ade00db0560d30d34b6006d827463e19d130036b6ea134c6e09401b58ac9cb4a339c00dac1a44a57b953016d5fc434a3c4c180b6a9bb159dac78c01b53b19cf92246802da912057f1b07b006d476424655ce78036a19613fcadaa401b50b99996e70a802da8310ce5d3786006d3bac3191500380369a9d310d4eb4015b4cb11c596418400da62cc5ed6a7e30a6d2c16344347398036959311d56e8bc19b49f79aca663ec08da4da0e0d52490036d25a4349b44e18036912e379a4a21015b46378a0ad6cba00da13805fdfa62b056d04e869b29a270236805d3966c66b801b3f939905a73d400d9fb9862e6a06d006cfc0a688a9af100367bcb38974862801b3d138932572ee00d9d76c44d8baa3056cea1c2b8ad8978036731034c34d21801b39269907673bc00d9c178505eb64b006cdcfc3489453b80366d7f3652cbbc801b36a9199d6703c00d9ae2c4872b9c9006cceb0747985a30036631134074d9a811b305c9bc9a510c00d966c4d10335d6006ca8d623c3dcfe85b653a834c0cd1e801b295c0cefb25ce00d94414c8eb3998056ca11a63d19cfb0036506f1391edd8c15b270b8be634e3600d9349c5922af07006c98aa2386dd0b85364a161825a92f409b23491922a73001ad90f5864da9b81006c869e248d5cc0803641c934d14d0f801b1fc00b741582a02d8db8cd1673584016c6cd6733e8b3d00362f9013016e18401b17398cf33245a00d8a9dcc7a539de006c4be864259cd7003621f81591ac6cc01b0ccb8b3355cbe00d855b8d9eb2e02006c219a7474854e02b60f831904e750415b059e1c9ba366c00d823cc5f79a66d006c0ebc65119c83003604b6141dad7f401b01931c41a437400d806445215b4ef006c00347479850d0035fedf3332cdfb801afee618e9673bc00d7efc4e1a52282006bf5943476c51b8235fa1116676b91c01afbbe8d2bb0af214d7cb98d05b3602006bdec42e71551c8035eda5379cc9fd809af65f9b95255080ad7a6cc5c3eab0b006bc1466cba97310035ddf1151cacc5c01aecb49adf661c400d75bb84ebab6e1006bac6a6eea94670035d3b011fc2e66c15ae8fe8b6c5583200d74740697e8075006b9de270b9915b0035ca3213692dda40dae50f0a1896b520ad71c0c4c5ab801006b8d3e2693dbd182b5c6363352cde4801ae2ee1bfb64b2400d7111c62f59f8f006b81a46f3593ef0035bf9734f54ce0801adf5889bfd6e6a00d6f7cce6251702046b7b1471828fb401b5bc5e184aa8cc401adcce8c86b391e00d6dc6046aeb9db006b64582f06543082b5b16e353b4ca6801ad8968c3a343ca00d6c3384a05b8df006b5972671e9b850235ab151a166354c01ad36e88a8b743e00d69a345a4ead45006b4b4474b580990035a14c11996e78401acf98098d36fc600d67720e7d3101a006b39922c68577280b59a713500ccd1801acbce08817748e0ad650245092b5a9006b25883460452a80b590c634b8cd06801ac7fa19d6a6d700ad62c5c5ae5ac7f006b15f265769c3b00358a541a57a072c01ac40d1936a71c400d601b4c5e339ea006afac227d15b138035757812fdadff401ab9d10cf6f209a0ad5c99cd3ab3372066ae2da31d8cec280356dbc1691eb48c1dab55809c9d6db600d5a7b45b41abf5006acfde73498a83003567b331ff4e56801ab1a71bfa64a9400d58090531cb3d1096abe9a30c0d11a80355d9f17736a1dc01aab9e0cf931f7a00d55b88e4131c7a066aad882bd257f480b5554d394f4652801aa9d4891db721200d546ac46f9b993006aa0a430b2d12f8035501614eb6cd5c01aa46908e4b730200d50d7c4813b93f036a7c8c68d19a6302353ca215896c50401a9dc2888e3740a00d4dc084d90b71b056a651c2944da0e80352c2b3424cd5a801a94f119406712c00d4a6fce35d1dfa006a3dbc6d12968802b516f5352b4c9a801a891b1d24e061806d44518cfd535ce006a22002728db52803510381994a55a401a872c0bd314e060ad42254e92502c0056a0ac22a5159338034ffee12866e1cc01a7d091d0f6152400d3d114c8f538d20069e8082c2157838034f292177ea9f8401a777f98c86730c00d3b5d054f9b2130069da5c243cdc798034eb673812c904801a757a0acc361aa00d3a5f46915830f0069c92228c8da4d8034e28415776c51c09a70de0c53d3ed600d380ecd6cd306a0069bd60303351e98034dbc71958a60e429a6d2d0c989341202d3589c5365b33f006994de738e88eb0034c7451a4260c0c01a62511b656573006d309dc668b941903697abc64cb9c3e01b4b9ad32d94df3801a5baa8aa1363c600d2dcdce08d236a00696a18234bdca980b4b3e011676e61c01a58e999fd66b0400d29d94e0a5232e0069478628d3da3182b49f0418b1a7b3411a4eb79bb6e50080ad273b4d47d3246046937c826925b7b82b49a8133e74d69801a4b680bc0f4f0602d24b14e51718c40169253026eddb4b80b4906d117eae58401a47a59c826372c00d23ae8dc432a0600691b582c5d5720803489b0149cacf2401a449c09207712206d22414e89b080204690dfc22eb5cb18034859612c56df3c01a409d9d1fa006c00d201f44f75b5af0068ff1a3407462280347e70122dae28c01a3f179a9ea639c04d1ee6c67e98d230068f4342b38d83d8034770e35dd4be0801a3ae988ab972e202d1d008663d94c70068e2a0305f516580346ba135a94c10801a34bb0c1e144ca06d1900c5fc2a4870068bce467b99acd003459ef137cad9a401a2b08999066e3400d15448d97d2d460868a9e822a2dcb080344fa9358d4c26005a27501ce2a222408d1238867678f7d01688a4431d8ce1d803443f61472ad04401a1fe69cdea231c00d0f7784875b891006876ee699a998402b4382f19ff62fe409a1b909b746552c00d0d234e8c503f8056860c86f6592ff00342f473a0942b0801a15cb099236df608d0acb4c7b538be006853c62417dc4d82b428e4146fad02c01a145b8a70b658200d0a228dba32a8a066849d071098fed0034228135c8cbe6801a110c0c9fd30ea00d0747453e6b26d0068367a26af5b458034119c1a346011401a08b28b1255c2e00d03dd85f1aa55f00681ba466b59b4002b4097c11c9ae33401a012b0ced51d9e14cff26057c7aedd0567f8ea2850da558033fc571283edf94159fd54988b672b006cfe400c61339060067ebb66ead940000b3edf238a347a58099f6069900a710400cf9c20667593110067cdb632714c3c8433e08732074e1d8019eef98cdcb223e00cf701066c791a30367b5ce2bd4d7718033d89e15de6bc4c019ec310a9ad62fa00cf586446dab8c1006797922a70d8b58033c89f1a21a15b4019e41b1b0a65c4c00cf1034c9233816006784ba63f49c3a02b3c08934c4ccb58019dfe31d04612d404cee898d8d52d9200676f4c28075a6d8033b5533975c5450159d8109a34a67a400cec00c44e4b917016758fe700191bb0033abe9137c6d814019d5e30b98b514200cea4dc65f394a1056751602aaed8738033a18a321cce0e8019d0688b745544e00ce82e05202b38700673e282d9ad55880339cda11bdae274019cc0d98f4670d400ce32f449e6b7b30067138030f2cfcf813387593738ca168099c2448b313594600ce0b94caf3374a00670534229cdc7680337c8c12026e10c019bd241a22a681c00cdd480501db4a70066dd5c2ccd563f80336bed17242a2ec159b5ba88865721200cd83e0e87b03420066bf9825895b9480335f5433854d708019ad049aa9a618c00cd64b4e803092a0066aed662059c8400b35504353d4c438019a9830ad735ee600cd43e44842b81900669b2670ed8fbc02b34ad211286e3ac019a5168934b6f4200cd0af04f39b513006683982d77556280333f6f1859681842999f4e8962f6e260accf43466a69113006679de24c7dbd281b33c8118ae675cc0199db48ba754f3e00cce7145149b3c3006667b42b06580082b332db1384ad6a401996f009aa36c0a14cc97a05063b44f05664b3a296f594580330ab833e94d2c821985189c1ea422400cc1fa05f3aa43f006601c03327c90d81b2fcd538ad474b8099793899ab26bc80acbc8e84f84b4b70365e398736c87c600b2eff1150aac5c401973938ae135dba00cb9954d09534080365c97667229ab10032e3da1451ace4c019718e093156ee200cb7cf84651b85b0065be402909d98082b2dbba360acb6b80196da118eba702c00cb6114ca85370e0065a2b6658d9b690032cfb7383f48318099651a99bf66af002cb1d04530fb23b05658df8280d5a208032c47736894ad8015961008a5c164aa06cadff066a49009096560302e2f54358032ace919d46311401954d0992b66ec400caa4e04bf6b65d00654cb26e02946c02b299c01850a801c0194c591ae365d2400ca484cc5a5385200651d9633ad45e080328e3513106d8ac01945291c69a366c00ca0b98d53b30480365046428ead97880327c8333034d8d80193a891a9c6611400c9c8cc5e16a5a30264d8ae62fa9c11033257c631d54df380192b5c0ac015eea02c94574d4d5307e00649b822338dbfd80324362135aad5c40191fec8cee3140a04c8bf2c5222b2870264560431eccca680322a123891c755015914191c2aa3edc00c89df85a31aadb0064463227a55a2780320f46162aab24401905fa0a383656a00c81be4d44d30ba0063f42a7376867b0031f9ac34394cd08018fc6d1a62a636012c7d7ecd7f52d420063e12e25e4db018031ec8c167d2abe4158f4099b8b24fa80ac797f0573dade7006399ee2aded7ac8031cc4d12b86d92c018e1060c8d52e2204c704fcd79b2d7e00637fcc66f19a730031bfb43190cdee8018dfbc1c9ba2b2c00c6fc144e8db48900637c0c71798d9b0031bd5219f26108c018de47992b66db006c6ee4053d5b0ef00636a2832074c0d8031b4f136aaca7b8018d8eb1cc0e21e802c6b90c4569b7dd00635a4c334c471182b1ac901390ad29c018d5e69a49a642c00c6a700e25b1c98036351a02e4ed39c8031a051122b2dc04158cfe00b255576204c67988d40330ba006339b862059c0702319b5612726da74018cc5e8b96b4e1e00c65fc05292b1d700632ef062ba9be7003196e235f0cb4d8018ca8888c8b6f4200c653cc67c9829d006326da25f2dae08031922319c9a2934018c739188b66ff00ac627a8442eb7fb006306466e3693b300318125126cada5c098c04019a0a6a600ac5ff6c61569ebd0062fd5e2d64d4ce80317b0d3276cda08298bbf189e6d67fa00c5da505d69a5e30062ec60262edabc8031747d113d6df44018b94e9c3c63aec00c5c90c4c2ab58f0062e45e694498e201b16ee7394dc4f50158b6298a567634212c5ae54d9252b920062d6ee26af5a7a803167a819e5a14f4018b3ae8cbff211602c595f4d1ab325e0062c9566f29922d00316235121e6dbb4018b0f519f86673408c579986041a0d50462b6b468d1992d0131558d36414ae88098a78d993966ce00ac5348860b99fd30a62998662329be901314a2015366bf34018a4a708b956f1e00c51d40d9f52a8001628e466cce9575003146c9360acb238018a29a098b16aba0ac508284ac0b60b01627ece3106ce6b80313ba7347d4c8380189cc309eeb676200c4df60cd1b34f8036269982a055837803134633759c96b015898680ab935dc600c4bb84e0cb1f9200625b8831684d7281b12da6113f6de9c01895f99cdd615b00ac4ad74d7eb2cc0056255e82fe8d0bd8031270717b168d8401892de991ea6d4400c49334c49737b4016247c471e58c0f0531221611d26dc740188f5a9c0ca40a400c4769cc53537920062324826f95a3b8031167235f4cb31809887b21cd8a171c00c43a9c4446b7b3006217ae260f5aaa8031083536374ae6801882ec0b59d527604c4124c4572b7770061fd8c271d5a208030fd7c38d4c65280187e461c3163b7c00c3edbcd22531c20061f24c25a8dad28030f7c835674bb980187b760a0ad65fa00c3da84e2f31a460061e9822b4656ff84b0f3c234754c7e015879c0988ca6f4002c3cc3859edaa490261e43c248f5b3a8030ef8a19c86215401877bd8a355641e04c3a0a05902ab590061cff62b66d6db8030e71a11476dde4018731789e63674a00c38d54cfa5335e0461c0d871dd8bfc02b0df7c3904c5b980186e128afb7592e12c3701c62559bb10061a3aa643e9b4b0030cee71479ac74c098669a09c1768720ac31c345ceaa61102618a962c39d5ef82b0c1b81931251a405860910cddf12ca02c3035c476eb6db00617ca426d0da358030bcf9173e697cc0985e660a0b365a600c2db84db5d283a0a61624627275a028030ad9032cecd60801856aa0ce830b6a00c2a9d4527eb14b00614ee62ae4d7418030a2c813676d1640184e0d0ca3325da04c26f285526af13006135462b38d6ed8030988714baac3bc0184c411930a6c3c00c25e985b7da7f9006129e82cfe54f780b0940418f4a5d24018495588d8d6dda00c24a70e1751d7e046124662cf954fb80308e4616afea3ac2d8442d988b66ec400c213204fedb2f700610666299d584f80307ded13c26cdf40183e8b1af4a591c00c1f3f4e52b12720060f9282ef0d22580307ba432a1cd6b00d83ca61c43a37ac00c1e4545481af8b0060ea8223fedb43803073ac36464ab900d836ca0abbb5c8e00c19c4c46d5b6cf0060cb1a339fc20580b064a71732a97bc018319a893556be200c1889cd4732f8a0260c26e2f50517582b05d4a126a2d7b40d82d1c9aada5d4c00c16344d397303c0560b0ee332cc6298330556631c0cdae80982aa68cb3d206a00c15110519db1b90060a77a23035b798030501b1145adc8c09827a999cb6678408c130b8cd4334560060965e2976d85b8030469d18bc665940181dea89d33672600c0e32456a5ad610a606ca62b84d67e803035723882c6ec811819c908dab6d6200c0c8e4d7892c7403605f2225ccda8680302df21800280ac25816db09955691e08c0b46c4ffeb2b50060569e66249a5e00b02b0e366eca7b8018146c9b7f64ddc00c095544d59b43300604974221adb97803022a31751a93cc0180eae8b7d34dfa00c0641c66758aef00602dd62f7ad108803015bf15e56b14409808b48b3e5532e00c043c451c8b16d05601b706e4e92f3003006ec19a0e293c15801d2196266a5404bffb1c5482af39005ffa3c2f86d0e4802ff7ec15746b814017fbc19ccfa14ac00bfd86ce13b1d52005fe1aa2feb5021802ff07b392cc4d58197f73e9b5b650a006bfb88c5346b033005fd1f62788d98d802fe7841837a7854017f3609bf7a40d400bf94ec4822b627005fc69826645a2981afe298387346fa8017f05c09f31658602bf7340556aae510a5fb8e232134a96802fd8753521cbc700d7ec15095536a7a00bf5accd3333036005fac1c32754928802fd44c32c74d428017e84d89dab665e00bf3da8530ab051005f9cc22b955648802fcdf815beab304017e5df0b4b751ae12bf1b844405b6ff005f87506f3e914d002fc15a38a346768017dfa19be76427c04befba44f09b303005f7364661e9a3d002fb55c394cc4398017da3d9cc8a15fc00be9f104a0eb55b005f489e62649b6602afa21f13a66cccc017cf501b7f64cfc00be7760d21b30e8015f3b7e2d72d400802f9c9d3632caa88017cde09a1ca638400be6b08e0191f64055f2f6c220d5b70802f957c34114c8a00d7ca190aafd5c1600be3f34e5051168055f1f4022c8db4d802f8f1412056d7c4017c0c0992ca6b0400bdf998d09331e6005efa1a32e946ab822f7c0e120c6d794017bdc388d2f6ca60abde0fc66728909005ef024327cc8b6802f779a19bda048c017bb0298aba6d2c00bdd274d6cb2cb0015ee0162c5cd549802f6cb431c5cd8b0157b65288c256cd200bda358d7632c0a005eca8625a15a5c802f64f813676ce64017b2220abd35b0600bd798cdbfd2646005ebc58645e9ad3002f5b7a31e8cd7e8017ac370b175550200bd594866e581a1005ea4342db8538282af51a217fa67df4017a88d9a5ee601806bd3d64e425145e005e9d6865759a6801af4e4632834d498017a5958a55d607600bd02f452deb015005e7fc2721c89fe02af3e4c15bc2b1940579e9f0ac015aaa02bcf2a057aeab9b005e789c25b55a47812f3c3a335ccce580179dbe0a585604e00bce814d0a731ac055e6f78684998db002f3258326b4d4e8017989d990ae6b5806bcbc7cd93529d2005e5dd062969b3b002f2e4815986b3ac01796db8ad7d591600bcaaac4e69b303005e4ce6736181c5002f25dd36fa498d00d792df8c6452ece00bc89284c99b3f3005e41c463cd9aec02af1b7e1120ada1c0178bd00afc5568e00bc5e44d8b52a58035e2efa304dcee480af169239a2c1a080178af18c555316200bc5214c79935d4035e275c25e35a26802f12c316976a11c01789079be76412400bc3824e48b1272005e180c642c9aca02af081439754307801782b39ac065a5400bc0d2ce0491e64095e0538280358f9802f023333fa4c8101577fbb9c4ee32480abbfbd45602ad27005dfcbe2282db2f852efd063904c50580177c490c5cf2fba0abbe1d0d2b33006005dec922662d9e0802ef2c018d2e5a9c15779421a5f25f980abbc808c8b3356a005de3502ab556d7822ef13036734a39809778160b183545604bbbd7ce0c31d46005ddcc027a6d92b802ee9c91124ad9a4017748d1cd76023002bb94b4479eb5b5005dc4602cfd5450802ee1e536734a368017706b8899b6cae00bb6f344656b603005dacd263819aeb002ed28b198f621e401768d50962b68de00bb2fd848f6b53d005d97d83349422b802ec9e414b76bf1c01764ef9cc3612fc08bb22b84539b633025d813066dd9991022ebe861321ecef40d75da41acba593400bad880e0851d92025d6b8c65fc99fe02aeb4681955638c40175a18996ca687c00bacea8cd9d332a005d633a2e855207802eabee18892665c157549e1928e6a1806baa1d04815b56f005d4ecc23ffdaba80aea65d12d3ad0ec0174f6719ad666700aba77b4d2553012005d370c23f0daba842e987a1717a942c0174b9809945673200ba5978e3371664055d2c6226c4d991802e95e11839a724c0974ab70b6e14cca0aba40645a92a797025d1c3624a15a7c802e865a15cb2ae7c15741c799d6a64dc04b9fbf44a46b493005cf9b863e69ab5002e7b1033014cf480173c9088dc56b4e08b9d638e5b90b44055ce79825395a3b802e6b66199b610a4197358898c126ba802b9a50047fcb551055cd1ea270f595a802e679c12b2ad14401733cb8a8b55c8200b97f44d9052968015cb3722c0f553a802e584235d0cad980972b479b5264ecc00b949d4e23b18e8055c9e7827b4d8f1802e4f00397f4232819727171b62e4d5806b933ccdef52058035c966265759a19002e4b0414bfabd5401723c018cb26b5812b91a7c664085eb035c8b9a6733993a02ae41a413e12c7240d72050093c3692a00b9021c47e9b53d005c7c2271658b9802ae3b32121e6d4340171c0b9a9865b8c00b8d4e06647851d055c665628b5d83c82ae322c34fecb9c8117173d9abf2593802b8b974c65b359e005c5cb073228291002e2dd6342a4c3f00d715308bc2343b600b8a67865858bc1005c4f0423575ac2802e26831131ad7b409713329bdea405c00b883505579ad0d005c3f1e66dd995f022e1f58113ead77c0170f548943768d20ab872e852c2af67045c36d6694997c5022e17ec1274ed2041570b9c0cbd3114600b853f8e64b0402005c261e330c435e80ae0fe012adad08c017078998a966b7c00b8040c65d988d3005bf86a2f86cfeb802df94711f9ad44c016fb689c82624cc08b7d374d3352ef0055be7e432a9462b802de8b218176741c016f3349a89a5bec00b78a68448ab5cf025bc4da264cd996802de1d733154cd38016f0a81cc4a0a3c04b783244785b51f005bb7f62b7755b2802ddb38157c6b194216ec4a9c246365400b75f84e6070634055b95646b8e9593002dc8f0180967584016e3d318a326b480ab71538441eb5cb0a5b81d26a0c970602adc0bc12eeace04096df898b0d3534600b6d848452db597005b6be872e6841d002db5e511a2ed51c156d85e8c36d330600b6bf705e61a0d5025b5f7c689a982401adacfd15dd6aac4016d668094af681a02b6b3044fd9b133025b57de26bf594a802daae633ab4c798016d1388c7db24d200b6889849ceb43b005b42e42cc2541b80ad9e1b192ea3b7c016ce3b8899b6b2e00b6600c66068513005b2cdc2f04d0ae802d9641164caa25c016caad8ca051a8e00b63bb8c6753538055b1d4622d75ab2802d8e261677a9ed4116c62d0a6755d4200b61b9cc59b355e005af73032b9c52081ad794f16236a524016bc460a6e35cca00b5c8a4632094f5015ad804692b97a200ad6af4317acd4f8096b18d0942367f600b58b644615b531005abad62e2b5201802d5ba917ada7f74016aba98b00d539a00b55be44fc0b10b035aabb824715a2c802d489e1431ac14c016a41d1921a689400b51fa849c9b3fd005a72d86f4d8ff9002d379113b4ac6240169a42892d3683a00b4cf80d0633086005a5c9424fd59f0802d2a3f345ecbef801694e6090e568d200b498945a7ea68b005a4b8262bd9a97002d2099187c660942968fbe0961b66d200b47544d2e52e9e005a395864859a1800ad1c571295ececc0568d6d9ac2e57680ab45ec463259461005a2ecc6bbe951b002d14a5129bace9401689970ae09556e06b442e0d9552802005a206232c9c3c082ad01223722c8d78016807a9c05638e00eb3e64cde55202e0059dcc42b3155a3802cec55140c6c1ec016759c0a005613200b3a5b4654189d50059c5542f394ff4802ce15111a52d31c156702909c85634e00b38094dd95217e0059bf5a30cecc5c852cdf2611b1ad2cc0166a099ca1a162c00b346b0c875343200599b2472aa8477002ccc66178da810c01664e91a67a5c3400b31938e2a3159600598ada2bb4550683acc13533e6cc300256600c1949666fc00b2f55c53eead7b0059781a2bbf54f5802cb442317d4d34801659ea0c34330ea00b2c3704e8fb15b01595fd8275358a6802caf5611d4ad1dc0165794890ed683a00b2b08ccb15331e005954b671058b9f022ca83f132c6c96c01653d488a5569e200b282ac58f6a81d00593aee64da99d1002c999918faa423c0164c368b18d50a600b25ae8c6ed347a00590dc626e558d8802c867a13796c67c01640f40914d67e600b2061062b594f10058ffc0688b97ca00ac7f36188ca5a240163d7a0bcaf3f6602b1e16c4f40b0cb0558f04826fcd8c6812c7770344acbe000563b749aada57cc00b1d334c48534f20058e07666dc98d602ac6fd238dac493801637da0979d654a08b1bad4d6032b4a0058d7ca30decbe3802c68ac38514644015633c7994aa668400b18dd457d6a9430058b82630a7cc7282ac5bd713016c9fc0162dc61bbba40ec18b169bc4e46b14d0058b11e63c29a19002c55bf14a26b974016299a99f0e610812b145ccc6e5345809589ab266dd98c9032c496214ccab72401622b3099e163f612b114e4650d8957005888566c8d93d1002c3d50331ecc8c81161e379ab8a56c400b0de48dc45230e0058594e631d9a37002c2a093244cce5801613950c759217e0ab09b6850e2af7900583ebe2657d90280ac1f3212dd2ca641560d320c8bb1a8e00b0525cd4052cee005821ea267958eb802c0d17395cc0f1801606409c9b6143c08b030604fb9b03300580d8622455a57802c033515082b32c15601459c47a2b7400b009004e15b12f0057fdf06a359641002bfaed188ce5704155f96b8c0a135b61aafb6805326ad930057d3de2c64d3e1802be72e110b6d2a4015efff1b65648fc00af7e0462c193cb0057bd9a64a399aa01abdae01429abdcc015ebcc0aced54c600af5cbc4dc5b1410057aa0870a68c1b002bd0361340ac69c015e7b989f73601a00af3674c91d335a005798b071cd881f002bbd3a326d4cc60055de0c0a70b5a4200aeecb4dfb31c1602577402234ada08802bb66e1139ad1b4015d8fa8c81d1bf600aeb9d84c4ab1ef00575c02267758cd802baca0170b28afc0d5d5a61ca1a0dec00ae9f985506abb300574e0a681e97cd002ba51612b36ca5c015d1759bec6395400ae7e14c83b3382005724486a11963b002b8eff15fbea214155c761889bb68b200ae39e0d1492ecc01571c0070298d35002b8da613ab6c224095c51109f6d5fba00ae0aecce8d3096005700586b199533002b7cf3360d4a088015bd349af2651b400adc56457f1a8650056d24a707e8c43002b6768121e6cd4c015b3a00983363a61cad9990c7c3338a0056c61a62829a19002b5af7180de69b40d5ac57095ad64c600ad5bd8e2dd127a0256a23e2e015153802b47833945c0fd01559df498956685c00ace4c8549aabbf005655d62e5b50ae802b27df193c6169409592f819d92606806ac8bf4e323110a00563c0e2a1f5605822b1dcb31874cf2801589b38ac33545a00ac394c4881b315005610942a0b560e802b041c313eccff809581988a98556f200abfce8472db3770255fd5c65ed98d801aaf7d331e94cd380157a188a66159b60aabc854c9ad329a0055de12278757f2802aed29161ce9d7c15573ae0a6ab595e00ab83a8e125175e0055b92869fd960c02aadaf01174acedc0156c718a20b5d0204ab61345b4ea35b0055aa826f1a8f21002ad1db14c06b3ac015682309e3b5f8e00ab39d4590ea68500559b646863975200aac939353d4ac800d564541b2464ccc04ab226460e697ed02558a8428a9571b802abfbb11ad6cdbc0155ede99996622400aaf3704a4db23702556e966745980802aab4263730c8358015595798d6666cc00aab8ec5676a97d0055538426d35846802aa760328b4c8e8015539988e1b669200aa9a60609d9887005548c62b21d4d782aaa39b146c6b76c01551aa8a83357a600aa88cc47cab30f00554308320845a280aaa12a3828c61a81154cbe99766630c00aa650455f1a9fb0a552fee2757d7f282aa9504342f4ba1819549b28c7db17ee00aa4c2ce46508b2005525da2457595d802a9149155e6a9cc015488189d1b5fee00aa43085af6a3a300551fc2232ed9b3802a8cee13daebd9c0d545118999561e200aa27b04531b3a5005508ca70428c49022a7b0531574ce28015339b9a4725a880aa992504af5b1af0054a5422446d94b802a468517c3a6f6c01521e98b1b94ca20aa905b0d79b27d2005460be675a97cf012a2ff6114aacdbc01515940b7ef435a0aa8a610563ea95500544f8429f755cd802a1fe8319accc780150eb189e0f5eba02a870a05346ac2d005434a430d14a63802a192b36a348f580150c3409505637200a854084912b249005429aa2f694e14802a14123795474b811507110970b628200a836f84bc9b11d00540fe2657e98bd002a05a816c3e8bec0d5005e0c0a530d200a7d50049f8b1dd0153e9682c0953848029eac317c7e6d2c154f47699c3a5f9400a7a29c6111963b0053c9ce69c295e70029e37f3332cc208014f0a78939363c600a78424639b8be90553ad546959963d0029d5f135ab4a258114e73b1bfca32a006a733fccaf53158055397a6641c993201a9c9c616eb68724014e3198c91b00ae00a7051ce48b010200537e562acbd4d980a9bcf11920607d4014da5e9b1564c300aa6c304dab3233a005354da640d992900299e1f13d16bb7c014ceab9c8860b4c00a65ba85475aaaf0053183a6651982d002984fc18d9a30b4014bd3f8b1bb4b4e00a5e4204d5eafeb0052ecca293d56308029719711c5aca0c014b7d1890f3642600a5b1084b3db0f90052d80c2afcd48680296bbb13c7abb2c014ad840a3ff596a06a569505742a7870052a38c247958eb8029507712aa6c48c014a38e1b8d6401002a512984c7ab03f005278e46385993002a9338a14db2ad841d498e40940562b200a4b94c52b1abfb0052495024e9d8b082a91daf1327ac0540148cbb9b9263f0c0ca42c70dd791dcc055209546aa194bb0028fc85337b4bd180147d438c0a12e3602a3e4f4c64d326a0051e7d0297f55ca8028f3ca35c8c9d6801476521b4da45ec04a3ae945b3ea1ab0051d0242946d5f48028e2093646c9348014709b9bce6372c00a374b0e37b09de0051b8b467f196f50028d38138e94217801466261c47a209408a31de44acfb0bb01518326241ed8dc8028c0941367ebd2c1545fac98a32651802a2ef5454a2a9d90051568067e696ed0028a6c7111daca7401453138a29d597600a27da8df1319da00513c226255994700289d6c152c6a6ec0144bb90b93f3dd602a227a44f6eae050051108a2a11551c8028864716086972c19441f788e1563de00a2083c56fca72f0551011263ea98d801a87e22330acbf8801439c38a5ef56660aa19b04c553324a0050cd7871f980750028661c13e9eb70c0d430818c6db112e00a1808855d1a8650050be6466c99785002854c411e3ac6940142591893f161860aa109286201903500507bb6225bd92682a83acf1258ac3e40141cef88ec5634e00a0e6c8d1832c4600506ba86d35912802a834d0351aca6c801418921af364c5c00a0c1fc5fb597af00505ea62a6954a480282e6332314c4880140faf08c7163ba06a03bec498db0c90050140024a4d871812809a6146faafd401403db89f635af600a01090c7c331660050058c290d55d08027fbd215db698dc013fc2e9bf662ecc089fd2ec4f36adbd004fd6d46c5692450027e39011356c83c093f1320a51b5652009f734ce20d0f36004fb2442f254d578027cc6b120b2c47c053e50209e375b6e0a9f25a4e187112c054f789c6539981b0027baaa1561aa0cc013dd5289293613a049e7c08cddb2e62004f3a802981d54783a799ad369b486d8113ca2c0a1d35886009e323461f28f09004f171c717284e002a7896d3481cad700d3c40508df3629a009dfdb4e38500ce004edf5e275956db80276776138eab804013b2851b76a3ec4009d83d4e34d047a004e82a22fb54b9880273f1712a56bf3c0139b6798e966204009cc23c5592a7b7004e5ff22328d89d80271ded38d4c0b280138ec208a1362fa009c3d584915b051004e1c18303749f280270da83718c772801385ff895755f42049c2b705d0d9c77004e12f4285356068026fbc4351f4a2a83137cbd893cd5fda009bcea4c5f73134054de126221ad8c78026edf0169da840c01374af0bf032cea149ba2a8ced32d46044dc9b630e3c73182a6e46313cb6b42401371c8898fb5d4e009b873c53bea955004dbffc64e597f402a6db673210cc1e80936cfa9ae864aec049b5898452ab14f004da5b226f6d6e48026d0f933f2cb23801367e90c6370852029b25e4c523314a004d9176673296bc01a6c7441783a67ec013639318b5a6254009b1888528daa57004d888e718282a90026c429122cec1041535fcb89b6d5bba009af86cc4d53152004d798423b758528026b2fe13266b9cc013560f0a7e351f6009aadf8d6b525fe004d54fe716e834d0126a9e91820a4be401353761c5ca0c600a9a9944e1950ebe004d46b270c3877e02a6a2f01862e3b9c053513498cd661c4009a7e8c55d5a6f1004d2f062bd4d25e812695f814e86a4d401349851ae364adc009a4b4c4db6adbd004d209c64da97df00268f13110d6c53c01345891c62e03180a9a1064623a8b01004d0224716a830f00267fd716bf67ee40133e8b0a20156d60699f41c51bcaad1054cf37e2e5b4e418026771c17ea655740133abc19a9a5bcc0499c7d0c8a53012004ce1ae65f197550026707d158aa99bc013379c18b2661ec0099b51047d9b053004cd3b268ad958905266858161f68de401333b41b98a38a4089996d4499eafab004cca52665a9719002663c6114c6c41401331b60a1dd56ca0099872061099083004cbc4c6c2991d30026589533874b5580132b6e894335eda00995354627b8889014c97622bb6d26480264b7512846bd9401321f80a6e3524a00990f5c51f2aa770a4c80a63083482980263f54361b48da80131ec91b79a3c0c0098f2c45f6d95b7004c778227215693802635a931accc21801318909a9364fdc0098b8cc549da7e7064c5202666996fb002625501891a264c013128a19d925988069892acde4d1896004c45f06d359029002621ae151c2a0142d30bff18b8a616400985cec4825b001004c28d62d5d4fdf80261290124a6be7401305d31b7fa3aec00982a24e2d302fa004c127e3061c87784a60840360ec8df801303da1c15a228c00981c8c628786fd054c0b58238558278026037c12e36ba2401300e7194965e3c0097feb4c48530e2004bf30c6a7993b30025f7e73639c89f0152faed0956d5dc60097be544930af85014bd7fa2ccad0b78025eb8a11fd6bfc4012f2230a39154a602977d2cde53182a004bb82430d8c6228025d41a11ceac084012e9c9992165f04009748ac4c62adf9004ba1fe6e168e6d0025d0a53704c7428012e72e0b31342c600972f5c5e7097c5074b920e712e83bd0025c64633f8caee8012e19309ec3582a049705e0c5eb3070014b81e229f5d42382a5bfa212526bd74092df901c51a0a740096ed445da599a1004b75582fd4ca1e8025ba43333ecb648012db4698db260480a96b568c5073094054b535c2508d77d8025a7a11466ea924052d0271c466108c009679f451cfaa1b054b3ab623a6d7fb80259d2432e54b8f8012cd4089e735826009661d04f72abe9004b2ab22597573280258a0a1139ec20c152c30e8c385160e009610b84d2ead45004ae6ba2bced1e380256d81160ae8be4152aefd08c53603a00956d48e20d0876004ab3fc3092c6ef8525599534d1ca250152abb508feb5f220095540c4cd0ad65054aa8f8690294d900254f9f16b767ae4112a6c18b7d7398e0a953378c7a32fa6004a981823e6d7cb80254a3b18a1606fc012a5070b4cb3f02049520b8527aa93f004a8134231b58018025394c188d619bc0129bcc8bedf28360a94ca78577ea3b5004a5786258ad71780252a88365748418012924708ce35fca00948eb4caeb2e3e004a45f22e80cd2a8025203813ff2acbc0d28fe78b55d3db600947e104dfeac8b004a3dfa2734d62180251a1113866b1cc0128aa90bda52b6e149442b04545b021004a1fbe705287bf00250d5a329ecb98801286170ac934a3a00942d34465dafd9004a13702afb52be8025086e3391cb1300d283ce08f0b5efe00941060e02b114e024a08126c2d91310025023817dc64f1401280680923f5dd60a93fcb05574a6070949f8f4260556c88124f914125c6bb140127b7c1935a5d540093cc68557ea5f50049e5da70aa85f70024f176381ec3fc00d277f08a233545a0093b96cc8c52efe0249d09a2338d7dd8024e4ec16eaa73440127267092835d9600938ec4c6e32f9a0049c618233f57da8024e13b34a2ca3801526cf91a26e54080a9360d451eda9690049acdc62f197eb0024d65533554b2f80126ab28b48b3e8200935300cf252b920049a8ae30d4c4c18124d2fe14f1a9eb401268990ab834b16009341bc60858f8100499d50662d96a10024c656382143db811262428a315535e00930e5447b6af430049852c623d98090024bb9d13c96adfc0925d7c0b9e333f60092e6b8daab1e7200496a3870f6836b0124b29711856bebc01257821a026558c0492a5404e44ac09054952142422d7808024a8ce378945bf8012540d1b5ba3c0c00928ad8d0252aae004936c627ded57c802498a21148abf640124c420baf3312600925658d1cb29520049246028afd4d582a48f9c1645a837401245991c1061df40092252060968ea30049116468f4949603a4834412b46b76c01241980b5933c060091fcd0e11b0bfe0248fe0e2e96cc9480247eda143a6a7f40123e1b9a02a55440091ed1c4f81ab0b0048ec7a2519570b802470f71549297a40d2366718a325f780291a8ac44ddafc70048d01e6935944f002460cb1601689040122ec9095fd5b56009174e0560aa4cf0048b3e0622d97e804a4518011e32bc0415226bf8abbb49f204913278c6452f6005489856680e953b012448d431f4cbb9801223cc889835f6a0091132452b1a845004884246d5e8eeb0024403712ca6b5f40921cbd192125cc80a90b6545ed1945b00484f1830e8c2928024275036eb46fd8012136c1a6ca4f000a90895460f08be503483bfe2cb6cff480241d96111f6be9c0120e239962a5ae400906e60d2392894054836042af15263822419e5180863eac0120c8998c265e8c0090491ce19b070200481e1c2bea511c82a40be43576c930811204f308fc35d6a149025f4dcc3198600480f5823d7d75d87a403d83251cb8b01d200409bbf62d00068ffe945b649c570147fed2227ed7bc8023fdd414ed69c3c011fcec1890a5f1c008fe4cc482aae910047ee60625a97c10023f5373832c3108011fa058b49d3c8a008fc528e0790dc40547d3d0705586510023d7eb126beb794151ebee09ca356ca008f51d8492dae170047a5e022bd579f8123d0e3131bab214011e628998b6591c008f26f45626a42d00478fba25b6d6848023c567111e6bdb4011e27f18fa65d14008f0520497dade70047793a221357b98023b784184762664011dab41a0c65394008eb5fcc8c32e26004759b46449971b0323aa4131cccbaa8011d2621890a5ea4008e8104c8052e6200473fec698693b30023986711156bd3c011c7569c366042c008e3a00566ca3a1054718e62a8fd29580a3874b182aa2f44091c3878c1c314d6008ded5c5a799d6d0046dd7c2e434ca680236e19362348228111b0930c0d31986008d7f344be5ac7f0046b7a26534969e01a35b953334cafd8011aaf80baed2dba008d2da45e9193bb0046911e65529689002347c737d9443b8011a3b18b4fd3a56008cea60e189021c01466d4c3027466d802332cd385d40e6005197520a2c3512a008cb16c5676a33d004657302861548c80232b2f13caaa9440119563092355b3e008c70805c51995b004636106f2a8a1401a3195f137caac5c0118b928958b59be008c576cd33d26ca064627246b1191c305230a5f381e42e3015184a10acb54682048c2328d135289e00460f5a2e44cc618023078037834535801180781ad9645500a8c021c4a8eace50045f33a6326973b0022f8121155ebacc0d17bc808c955ce2008bbf50cb592c740945d02668e594010022e73716aea717c011737d897dd584a008b97785a6d9ce90045c52c627d975c03a2e1973650c7ba80116ff988a335d5a008b6a3cc5252ea80545ae34250b56818022d6571125abb0c2916abb0bc23290a008b5434527ea74b0045a0066836948b0022ceaa336ccac1829165ed19f4a535c048b2b304af5ac91004592e6237157138422c45a315f4ba1819161809a2ce5078028b07cc4b45ac6100457ca229e0d2fa8022b54b17f9e36740515a2d8ac7946220a8aa9944612ae490045407a2a6f525580229e5332014b6b80114e849ac9645e4008a72085f3a9041004535086e858b7c01a29a39146be9f6c1514c1b08bc75c9e028a5d68d12b2848054520c22c14502682a28a761679a75cc01141d5189a65cf40089e9dc5c66984d0044dd8863ae96e300226e92174a6598c29135438ad9b442e0089a0bc575ea14b0044c53c6e268c35022257b811ceab6fc0112a6a0bb5b29ae04893d5cc5872e2c0144878e2d00ce7a80223c79156068e2c011189c998f656a40888c304c7e92d6401444b982598d5fd802223743170cb818011111a08e4b5b3e008876d860e1849500443a5e62f996f500220b8c12c26aff4011053519daa5364008827a04dd6aa5d06440d9a2561560c8022009734cac97c8010fd561c16a0bc00a87e0d84681adb50043ee46234f56d58021f4c116702742c050f3a39a20a4fbc00878b88c9992c8c0543c5882e1dcbfb81a1e1d431174b898010ef821c0f60f240087745457d9a0130043b2e6258ad5e88021d658350649350150e85c0a16b502200873b24cf9b28f200439ca2635996c50021ce421753a546c010e66599b76548400872c60cc2b2b3200438fa065ed95af0021c744147569c3c010e35998b865b8c008719a0dee30fea004389e26219970d0021c27b34aec98c8010e115990d659dc00870668c5e32dba004381cc700a84f802a1b538111a6b80c290d93e0c11d0bca0086a9d4dfe50af200435292303343a68021a37c12206b32c010ce3789cd35346008650884c12ab17004321b463e9967d0021854f1648276d40d0c27a99aee54680a85fbec459dad990042f1a863d6967b01216d4931aecb508010b5bc1c0f60aa40085a444d7db1f9e0042ce806a6691d50221652431d4cb428090af9c89ca3530a00855e6c49c1ac150442acc0703e825b002154ad34a6c97c8010a85898e1a5a2c008542b0dbcd182a00428d5826af550a80214175177f6489c010a0ab89d1f528a0284f3146019881300426fb225a8d59d8021345515bba82ec01096018adeb415e0084a724c66d2d2a004252fc245d5630802127713786446500d0917719daa51fc008485645bdf97cb05423fa62fa8c642812119ac1504690ec1908c68089b55afe0084501cd29325c6024226b0641d9641002111b4160367bdc01087c7191ca587c00843988c48d2d8a004219cc253355c981210c32155768a9c01083760880b5b3e00841a0c4ab4ab67054207fc258bd59982a1011033974a4e801080790aa4f45c60a840210c9ab2bde0241fa286345968001a0fa8037b343a680107d298afe33e0a0083cc785c8695ed0041e11463e596490120efe515c5a810c01075d68b30d38a6008395a05531a2bb0a41c90e2cedcdd482a0d956138b6a4dc010695b8bc2d220604833f60d725201204419ede63c296490120ce6612fe6aa4c01066b11aa8a4510028313144898ac2305417ee02fb2c58f8020bca036dec60b81105e0c8b88b2c7e0482d714dfbd08d6004165ae266fd4fa82a0af7116b5a660c01056c88b79b2eae0482abb855c9a1c3004149ac620e96ab0020a4bd35dd47da00d04da49bc4a20c400825c80c66b2cbe004121f26d518ce50120906c17fce190415041ce8c01508e200818fa84bb8aa630540bb5e2b42d03f802059b834ff48e980102bbf1926a572400813e9051cda5d700408dd2300a415c82a046da168b2697c15023388a58b49c200810ca44872abd7004085262312564b81a03ee2325e4ad700d017011c016033c008081e457e09e35054025c22d3b4cc180200daa356ec850801005040a7c546f2008011dcc4dd2cba023ffe2623035636801ff90a178263d8c00ff26989a7b5232007f79fcd21b2530033fb43e63d295e7001fcee915c5a7c8c00fe73108b6d58ba147f1fc058759cef003f8d1627f55387801fc0d917f46089400fdad40aecd3d1a007ec818c6832c16003f62fe6d3a8c87001faebe142d6993c00fd3db0a85545a2007e98484f81a74b003f46662fcd4280801f9a6937ddc19f00cfcc3f9bf560804007e5c8451bca54f053f28fc65d994e5001f904613686a25400fc5008acf13f7a0e7e1544dbdd158a003f053e2fcf41d5801f73f917d0a1e6408fb8240adfb3dce007dc0e4cbbd29a6003ed1546a3a911f001f660712396abfc00fadea8ba9d21f6007d6180cb1b29ee003ea6162691545c841f4e831334aa3a400fa4ec19e9a4e54007d20d05f928237003e742a6c148e6a009f39f233f5c9ab00cf9aa388a735826007cd210d4f52172003e67dc6f298633001f23591319aa43400f9169095315406067c586ccfcd269a003e2b4622375612801f1012376b43be800f83339bc9a186c007c1618c66b2b9e003e06b6293e5208829f013f3682c643800f806b191c65574007bf818c52d2be6003de53222d255db829edacf17ae624b400f68651ad463d8c007b3d884ef6a6fd003d7ee42caccd06801eaf6411352aee40cf4cab09e554d220079b620df15028e003c95b023ced553801e3cd23637469a800f1c22889e756c20278ac1c5e7c886f053c4ff624b2d4ef801e271a36cac550800f102e9bcd211a8027877d8d2bb22fe003c30e866559408029e17fc343b4931800f0a7f8a19d49b60478340858d29a49003c19962c5ccd39801e08b1115caaca400f04498bb9b181200781400c8052a52003bfd1226f2d390801df52e333249f7014ef7748b37d30960077bab4d7b31c26003bdd1e25c2d44f801dee3f1406a957c00ef67d0a4ff462a0a77b2445a429719003bc536225f559a801ddf71112caacdc00eef4d0a70543ce00776a14d5ab1f28053bae022f62c1f0801dd34113a469a1400ee8749a396476400773558d2f72274033b92d265dd9430029dc58b314dcac1014ee18a9af8a37a40076ff3445a9aae3003b7b1c2cb74c52801db38e36fec493800ed9bf98a5a55ec0076b380c8f529b2003b57a4220e5597819daa88331949f7800ed148188c65634007683b050c2a487003b40342c194d74801d9caf1652a633c00ecd791bbce14880a765b88ddb50b48053b228e2bb44e16829d8733169fa582c00ec38a9a1164944007614d445caaaaf003b07ae2abf4f85801d7ea5111d2abe414ebcc3895ff51160a75daf046c6aa4d003ac95623535529821d5f3d32d64a11014eadcb08bf55502007561105341a1ab003a98dc2bbacde7801d47dc32f949f8808ea3328945f518a1e750bc053cda0f7003a77d02a754fc7801d3b9d32b0ca1e800e9bf618baa54e40074da1045caaa6f003a5d726e3187fb001d2973126b6a3dc00e92de9bcfa048c007483d0db7d12c6003a3d382e5b474e801d19a1153e67d4c00e8a261995a4e6c00742d904c4da7690039fefe283dd21b829cfb9213f2a933c00e7b2b18f0a53700673d8b8cc2b27720039e068667a9371001cde91133729bbc14e6d610b09d338a00735b1851e3a2b105399c5229b6507f829ccd66127f6a21c08e64268b65b262e00731ae04735a9af00398bae2da6c95b801cc47e123c6a3ec00e5ebb0a6dd41ca0072d3a052e5a17f083963226ec184c5001ca3813682c574800e51320ae2b3762007288dc49a1a89500394342678d928c029ca1563739432b800e4d1f8b1ab30de04726744d7251b8805392ac423da54ac809c917536fec40c800e48338a543435600723bfc57049bb703391de02c3f4c85801c8c4d3788c0cd800e458189b5d4c360472266cd69b1c5805390b5c6bfa8cff001c7de33637460d800e3d118910351ea0471e2d85b3792730538ef5a62969503001c6e2f32b5c9f1004e309e189f65410027183c44d22a6590038bcb02dfac7e7801c55481352a98c400e27c51ba2a15e4007135404636a9a3003896866ab68eeb001c413e32f149c7800e1e6508f2d523a0870d78059aa961100386350663d9351021c30221193aa61400e16d61908a519c00709cacc50329da00384e4c29a0d045801c227b132e699b400e10be08cb352e600706ac0d3f31faa00383470256053ca829c17ef349ac85c800e0a100bab1113a027048745df6806300381d96271d52a0801c0304340cc8e6800e009998d3a528c006fef784728a9130337ec9a22fcd4b9801bf5b713f9a8f4c00dfa09995724ee8026fa7fc4b42a7270037d3c2246b542e801be5a436a0c4de800df22819f8a47c4006f8ee8cb13273a0037bffe6d558981001bdea1354ec76c800dee8d893ed4f86006f38305dcb81f901379aec2778d23d801bc5ba16b2e49e414de26c995724e98026ee31c4e46a4f30037668a2ebb42fe801bafee1750a1e9c00dd5a69adfa354c006e70f8cfa323ba00372b3464849402029b9239120f6a16400dc778888dd530a006e3264c643290a003714fa6b0b8e06009b8a3214c66804c00dbcb098a965280066dd990d71b1a400336e65623ffd42a809b6a7015486755400db2c9996764d7c006d9340c5bb29120036c3922bb94cc4801b5e5e12ada9c0c00daee40baed077a006d6190da4513380336ac542914d081801b55fd153aa764400daa430b56523ee006d4390dc930ab600369d90228f5495801b4cd936d943eb800da58b8b49d260a006d1d204ef6a403003684f42e67c492829b3f0513946921400d9f699a7fa3d74006cf2f04a19a72d003655f6278151ec801b1e8f35fb4612800d8db01923a4f2c006c52644589a8e300362856630e945b001b107f173fa1c2c00d85d8997da4c0c006c23acce95241e00360dc6263352d9801b03141361293a414d7fb18a7cd3d1a006bd668dbeb0cde0035e31e62fa944f001ae2e9311eca3f800d710419e8646d4006b7fec56e199eb0235b6782d4d48b0801ad61432a4c9a9800d6aa88a1754402046b3f3c4545a8bf00359e902dad4760801ac86d146fa83ac00d629a091db4ed2006b09185b3e8f1500357fa06da58764029ab157165ba516c00d57c31881a51d4006aac70c8552798053554622a2acec8801a94741679a4bcc00d49771a0b24448026a412c53aa9e6f00351da86476939b001a835813d6a8c0400d41779932a4dc40069f80c478ea7bb0034e5b867fa9131001a6db93297499a800d34de9b6f61abc14699a4cceb5236e0234beda28c7505d801a5f04316b4a12800d2f460a2ab41e20069611cc7cb27880734a29c6909900b001a4b72159c667ec00d24c919db6465c0068efac5919946d0034698a2e77c09d839a30c4369d4427800d18288ab47365e0a68b730d83d165600344f0e27ecd119811a20071681a473400d0f049b83612fc1868733849c1a67502342a60245ad378801a10801270699ac10d049e08bf34fda00681758c6e5279e003404b869c18f050119ff0a16a9a3e4c00cfe158af0d2f260467ea1c5119a0d30033f1c6265b523e8019da8413cca8a2400ced2e0a16f421a0a6734b4cdbb23b2003399a62300d3da8119c328331cc925800ce0fe089fb4ff20066f9e0d8e5142e0033758e2489533b8019b09f362d4523800cd6bd090354dbe0066a4b8dbab0a8805334fd2667d920f0019a5be330d4928800ccff89a02a42fc00666fd454d69bbd00332ec66b698c33001994b13136c9f7800cc916090454d8e0066407c572597c100331e226756915b00198e6c316e49e7024cc59989cd345c600660800c7cb26de04330112681d909f02197fa836b6c370800cbf6b089e74f820a65d7044a0ea5c50032e678652a92cf0119723835fac57e014cb59a98db64e4414659fb453799d730032ce36271ad178811962c5166da44f400ca6ed1b7ce0f580a64ffa0dc6b00be02327db469b28eb000993cbe165ba479400c9b800a90d37661464a708cda5232e00324fa62dcb44ae8019276a33acc891800c8d9a995124a680a64616c5c3e8315003227b02c8cc9468019107216aba359400c867708d0d4de60064233c47e6a66d00320afa23f7532d8018f3da16fea150410c726d1b33621800a637e145706970d0031bd66278f50d58018dad5167d63dbc00c63dd994aa4a1006630d1cd29d1dd6003178ba6d9585280198ba3216ce627b400c59c209a9946020a62b074caa324c600315484649592c70018a9d4146c67b6c00c54568aa21348a02629828ce5d2216003133aa2bf14a63801892a5126aa94bc00c42f70a5d53a620061fc4ccc3523a00130f94e6ca58870019870f41304a8ea400c36400af212a8a0661af6c46c4a6570730cd84248a52ac82985f1f14d2671f400c272209e69420e0261131848e3a54f05306fe2233953248018338c35b4c59e800c162b9b66a10440060a964c675263005302dac27d8d02d80180dc115dca53dc00c0625095e548120460237cca2d2456002fbb24651292270017cf693611c4a1004be3368971f46ca0a5f01a444b7a64d072f3cbc69098ea3001799273434c7ae800bcc759afb22698025e5ca4c953248a002f27e028a5cf0c819780681119e990c0cbbd848a1f73cd2065dd96458d09045012ec1b02c4948748017562e1232691f400b9ba40b6430756005cd9ec5b378053052e4d346aba8bc9001711781343a869400b81cf98c8a4a9c085be44c4be0a275052deb96234ad2978016f54435b54523800b72320aed5265e005b8a10444ba5c7052dc07668f98e4d0016d997110ba971400b6b048b00b22fe005b42d0d1ad1ce6002d9fe2632d92910016ce8414362777404b66bd9ad9a28d4005b07c04f5a9f5f002d7cd8650191b50016ba7f141a278cc3cb5b1489fe53d6e005ac08048b5a40f002d5f502c4547d88016aaf81155e954c0cb5457890cd485a005a9d1cd0291e74052d4dda29794d848016a39615836572400b4e7a1afca22e4145a6d884ef19f9b002d2c1a2ad6cb3b851694821488a701c10b4692994fa45ec045a2468cd6320ea002d0df2237dd254819685eb3646c358800b3f560b2151b1e1459e8ccd2551bae002cf2546c9b8672009676fa36af4091800b36140a945304e0059aec0c8bb23c0052cb456654d915c02965986147f66fe400b2b880b1eb1b1e00595bc847b9a433002cadc6628c928e0096544f32ed487e014b280b9882a4ab006593e2c4851a3e5002c967462aa9280029647983134c946800b1e249a6f633840058e71054cd9797002c6fe66b7e898d0316377b31a2c923800b1bbb0b1931bba0058cfdc4956a33d002c4106643e91d300161ba611fba8f9400b0c7a1ad1a27cc0058505c4776a403002c01dc6b8389520296001c137627ff414afd638a8ab301e0057dc1cd6351478012bea30684a8e9c0095eea6120da8e7400af66a89833429a04579be454ea96ef002bc7442d28c1d28015da6012cba876c00ae88008dd5481e00573e24d1551c30052b9af8272fcfaa8295cb9c11a1a90b400ae3b20a635337e00570bfccaf521f2042b834c2856ce748015c05c360f43a6800ad8630a45335fa0056c174d5f9148c012b5e2628e94db48015aa5412a26887400ad38d88ba9488e0a56810045e5a43f002b3a8663b991cd001589cf13aca7adc00abed70a7e1300a0a55c2384e249ec9192adcbc6633904a0495657b34c5c653014ab1a088efb46ce00555884d0bb1c62002aab342256d22b801551621582a4f4400aa89a9aa3a2b7400553958d9a506a2002a7a38256050ca82953bff33c64783014a9d7609cc53d720454db98da09003c032a5dbe2ca3446980152e3a1677a105408a962d19ffa3a140054a84455429539002a52d826874fe28015190412596890400a8bd599db63c300a5430a8d509157c012a144429434cd680150680336947cc800a82fc8933d44160c5400ec597d86990029f8422b5548d78014f0d215c96417c00a771018aea47840053a2dcc95d220a0a29b4e0632c91b20194d45814cca61a400a69d9995c6423400534c104c62a0070029a41e2962cc7f8014c62a144666ccc00a592e0909544de0452b278591687dd002945142becc6a980148c91364141fb808a45ab19ee639cc0052079ccd9b1eb00528ffd22b47489280147e27144866bac00a3f0489715406200516ad0c8e521d00528ac6222f0d18a80144fab13eba719400a24270a495322200511724d64b115200286f902c8ec2bc80142dff33d2c728810a0f349a5ca2fdc00506a2c4e199dcd00282d782430d0ea8014145532b0c81a800a04998ad831f5600501248c57522f2002805dc6af288f10013fa241134e8bfc3c9f4cc99cda3a8c004f923c4683a26f0327b44229d34b268013d666335147908009e7641904a4304284f1348d57712840327827e2c46c3c48013b9ce3268c8328009d9b588ba54512004ec7944711a20500274a0266f68ebb00139f3431fcc8658009ccca1b05611dc004dfeb858dd82c70026e22e25c04fa582936f8231aa487f00c9b7508b0831056004db688c8d920ec0526c3982c65c19c81935fdd3172c88c8009a8df0b0cf0c3a064cc840d23b17b2002651562c5cc01980131a9b1470e61440c98cc68b16f005a064c5e0057818acb00262c4e625591270013119035f642410149857b19f3a35cc004bb130c5e321c60025cf9c26914eb38012e62a121ca825c009699e99d96375c004b3d40c92b2022002584f627234df680128db01227680e4009457c9adce17280a49f200c7e9206c0724c3b822aad0b780125ad4121e6804c00928c90afbd0b6a004940a8d6d50b5e06249f2829394b1480124eb3147665c34009211c091cb3f7e0048e1bc560a8def00246e0e6c0a81040092300e11ce681b400907a4088ab42de004835f0539e939500240a36633290570011f6f71226a7e84288fa139ae6e10d80a47cd2cd21b16300723e0602796cd1b8011efc7132267374008f6e4994463d5408479ce4521d95e70023804869fd89290111b84a3579434c8008d9b698d2a40b00646cc4c525b9537052320c669fe890300118fa014dda4c74008c5d988a55415e0046197854ae8fdb002296d8280d4c1f80114a133119482a0048a21b89b8b35be0044d5ccd15316560022593462be901d01112b2d3416c5ec800890f08a0f32eda0044397852d393610521e36e2b0cc5268010eb90340ec5e40148742b89d1f334a0e439ce8c7551f320021c5502b2444a68290de7f310ac81480086eb119a36363c00436d90c84b1eae0021b6506b5583870010d5c43256c78000c8661b89da53252004306e8512595ff00217ea62520ceaa8010baee121de79cc0485d0e08fd33d7a0042e0b4443fa01505214b1626d4cd2180109bef1455655bc00848aa09f2b2fe200422e9454508f3b05210ade285d4b1f81107a4d15a1618fc0083ae5092113ba60641caf8519d94c70020e25226a7cd2d8790702a356542bc800836bc1ad320ac80641a5f0c4031fe60020cd946b6a812c049061fc331a46cb01482cbe9aa121928024132a053fd8f990020940a66248d9202903a01158f21b4404816be091ad3b460040a8d05685845f00204c526a398703011023fe3326c6af800811e108e4b3d0200408a1cc8f51d82002039562b1e4327809012d311dc67914008061a0ac830bd604401ab4cbe51b320a1ff93c259b4dde800ff37a158461a94007f45908ed33c46083fa1d855428aa7001fcb6a675a8c17010fe5013376464500c7e8dd0958137d60a3f2a8cd07715a4011f93fc2220cf9a800fc869140da57f4287e39e89d0b307e003f19e8cded18ea001f8484652a8e19000fc1e831a2c7938007d7fd09e832e56003ea3c8d5db06c2021f47ee6af2833f000fa38e128ca705c007ca038893d3daa003e14944d2e9965001f03242586cdab800f7f2b32ddc6bd00c7bab89994633b4003dbad0cbb31aa6001ebf0e2446ce74800f5861335346428087a98d88aa53cae003d1288d18d12f6001e7c9c250b4de1800f38f93571410f80078ba4097f3341a003c56cc494c9c21051e21ac2567cd82828f0f503231471b8007841c998ba332c043c05784e21978b001dcd1023e6ce6b800ee6011281e6d742476ca51a34a2424003b531cd557061c051da11e26a6cc2b800ec969154421dec0475ec20a19926c20a3abfb0cb451a2e001d5b0a266acc58800eac59143a64c8c007548108e1539de003a84dc456b9d99051d367a63868e73000e9a2f129666b340074905190863854043a1ba053128e29081d021869a286c9000e7b213178c75180073c7b093a1360a0a39abd4465b9cf7011cbe5c64898d9b000e2478154ba051408705df08ba9398e0a3802704c629839001bec0223c14df3800ded55353ac0e38086ef8498bd639200a375e6050959251001bac6027e949c4800dc93d33a5c54b0046d3f30a77d12ea0036518cd4d50042001b201a650d8ce1000d8ed232a9464f8006bf8f0a0e323ca0035cfb4c7b71b3c051ae64a281c48fe888d5b9711ad66e3c086a2fe9a76a1104003511dcc8631a76001a46d666c98add000d223f1232a67440066a198917b33b200334e24d1f30c960019160822f6cd7b800c75833489c2db01462b06195d62e440030587ccfbb109e00181834297a436c828bf612141e63b4c185f552994aa2ebc002f786cd35b02e20017aca02346ccf4800bd4d9314dc69d0145e46388a4734e20a2efff4c63d19f600177e6a285ac6e8800bb517127365e5c005d9559a16a1b24002e6670c76719140317140c225e4d27818b840c34a1c1990145aece08cb132c60a2d50f04feb8eb905169d74297b405e800b3ee8127765a9c005878c08aeb32e2002c2dd8452d99770015f09a2412cbe0800ae3e911e0a609c00570418a3fb0d0e002b1e70c8f516fe001588c6652e8ae3000ac382138f642e40055a6e189e6326c002ac948c503191a00154294257f4a5a800a7a171199660fc0053b6788c5330ba0029d8305175872f0014a9e224104b45828a014533e8c30d8004fc3d9a2560cbc04276050456b97b905136c6c64da8a2900096578315545ac808477e09940a25e40822fb8cc825149805116674680983150008ab0631a0c56580044d83895fd2316002257f4cd9b0d580511227c63e18a4d000883a631aac55401443e5e19a9a1acc042155704e718aa5021094382801c1c78288364e321ac4e48184199988fe127ca0a209e644a59916d00102f1666ce85d30007e95013e260d8c003dc8b896531efa041e9128ce3b08ee000f260224bec8838007583c12a063ed4283a82209d1f0b36021c7708452f93db050e00742200c9fa8006b9811398a0f64083594b89a630a4a001769844a418bd5000af2e462c9885500054f5633354032004293dd089fb208e0013ac1847268c93000822ee24ccc3768003a11511466354c001cb179922609cc000bcad4c4850a920004c4aa62c380d20180ff32,3318)
  | 254 => (0x85f7c858076d842493adbe8803b53c106065ccd201d8ee5008b6f9eb02ea9f44652d9f3180f4cb240ca7789e4039e4aa02f0be8c201c9d4880f26f71300e4b6f068d291f180f2370607a37c35c03907c418856907a03c580e0414ecae500dcec681aadeca901ead04a1409657fc03412be25c1abdb4019db1512fdb5b9200ca95a417f2ed1f8063790049b1578c802e66e822fe6ccb4016b37c0b8b2457602afd6248d1db0f90055b2b610b8ab1bc0aaa97c01275aaf002e999e12a4338160068f6f0437ca6a280af67a021a7d2fd4056e125,26)
  | 255 => (0x47b0dce5807b94ac11c8cf35c0bdb6b50c9f6411603ed22788c7fbaf102f653f2026a7e81417ae37c013f5f3c203d66cd8a4966f0e05ea88d8a131a75b00f5439a089fbbf2c07a1d5b284c69b1403cf5591438d4b7e09e7a58846993c0102f33c3a34c1871280f8fa0d1713cb4cc07c7b718956274a603e2e53852a9362301f1597e150d648240f8ab9221d2eed140bc469f01b6ef19d03e133dc0f68f7ae81efbaa406e6bc25c1777863059abc9ae07bb66c0464ec19305dda82019016fdf82eeb28c31ba8ffa80f73e9d11c0cea6c07b99db82b1de5e105dc44a80f0b772282ed23e050555268807686561139ce9f407b19e39359d59f601d846f006417a1380ebd8b404dc7c8b4175e034259a6c4f403aca0694041495e05d51f841d0ce97a82ea820209e77987c174ff7517274a6ec07a65be0c40240e603d257b827ef4c5182e86a442a3c98ff8174277b19f542fe40b9e90e114c76ec605cd38a0559f301905e583100893b9c6c072b8a0037a5d5d21f9595a90e5b701201caafa45413313702e4e06844765b99817218e6278fa945c1390a3181b82ea310dc7da7c8cafb59f02e3e88e439bdbcd80f1f0871808c85ec078e4f50cd0a1d0e05c6a8dc93f3b06d02e229404797d9de80f108340699ba6c207878260ba024c1e05c3ae94119f71be82e0bc7224a49afe80f03ca6196344014078097e8890a6e1603bfe948447b370b01dfef0452234a76806ff6c812834d614077f4c091cbf66e205bf3638648313c501df885c537042c382efb5c4148c4c23407796108495aa1d705ba0a78088cf51d81dcbb68075c7929406e572414f04bab40771e1f8a9fe5b2603b8eae4871eb56b00dc56be0c77b477416d9b771826c702c076c14814a0719c605b5a17c1c14e3de80d97d7c284697f280ec66f8025a3cd46075f5470342dcb3105ad6b24115eee7f82d66c18233299a580ea62fe16ebc89340752a9c80e5de53103a671ac5d8d1e1b01d2e6b00bb773b3c0e96b7e16d5487540749d5f1134762ba05a3e8b08a63b0fd02d1bd9e443458db8168d3da0171bc9ae03461cd02b31d1bd03a2b1e863e904e301d157aa0e0a6ffec168a1df14cf4aa94073fd8e88ae663fa0d9fe5302153523680cfc6c42237990680e7c193258c29d040b3bb3a8add24c82059d11d008e1703f82cdaca40a37b448c166c3bf14ccca6ec0735d4d83bdeb423059a7b7c58f3229702cc4b16316281538165e38212bb4ba6c072d5a103bdab1010195791088d1aee500c994fc4c7ecffc80637d1807783569a0719c3d8887a5cca0388c60c46b32d7b01c371da2db18ccb8161aba0181e415040b0b11a8bc26235205848ccc444d2d9702c21b6e0414763cc160fc8c03453a80a0b076199268949020381b03851e524b902be27de061c7480c0def0e0064f5687e22f498b0b73629160379a2301566de6882b985942e5086b7815c6ec4125749a1406cf63101edec3530364996c5551180705ae712c246891e980d67b54265d62abc02b04ea8a8ae2ffa0357adb016ef479681a2ac8447404d088151304a24c4a355c02712e801fc9a3db0533a9d8916b8d850298ad7e228789a980c6a26a,141)
  | _ => (0,0)
private def exBits (r : ℕ) := exceptionMask r (extra r).1 (extra r).2
private def pass (r : ℕ) : Prop := (allBits r ||| exBits r) &&& desired r = desired r
private instance (r : ℕ) : Decidable (pass r) := inferInstanceAs (Decidable (_ = _))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c1 : pass 1 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c2 : pass 2 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c3 : pass 3 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c4 : pass 4 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c5 : pass 5 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c6 : pass 6 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c7 : pass 7 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c8 : pass 8 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c9 : pass 9 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c10 : pass 10 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c11 : pass 11 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c12 : pass 12 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c13 : pass 13 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c14 : pass 14 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c15 : pass 15 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c17 : pass 17 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c18 : pass 18 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c19 : pass 19 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c20 : pass 20 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c21 : pass 21 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c22 : pass 22 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c23 : pass 23 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c24 : pass 24 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c25 : pass 25 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c26 : pass 26 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c27 : pass 27 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c28 : pass 28 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c29 : pass 29 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c30 : pass 30 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c31 : pass 31 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c33 : pass 33 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c34 : pass 34 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c35 : pass 35 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c36 : pass 36 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c37 : pass 37 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c38 : pass 38 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c39 : pass 39 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c40 : pass 40 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c41 : pass 41 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c42 : pass 42 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c43 : pass 43 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c44 : pass 44 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c45 : pass 45 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c46 : pass 46 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c47 : pass 47 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c49 : pass 49 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c50 : pass 50 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c51 : pass 51 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c52 : pass 52 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c53 : pass 53 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c54 : pass 54 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c55 : pass 55 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c56 : pass 56 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c57 : pass 57 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c58 : pass 58 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c59 : pass 59 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c60 : pass 60 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c61 : pass 61 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c62 : pass 62 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c63 : pass 63 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c65 : pass 65 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c66 : pass 66 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c67 : pass 67 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c68 : pass 68 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c69 : pass 69 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c70 : pass 70 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c71 : pass 71 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c72 : pass 72 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c73 : pass 73 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c74 : pass 74 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c75 : pass 75 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c76 : pass 76 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c77 : pass 77 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c78 : pass 78 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c79 : pass 79 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c81 : pass 81 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c82 : pass 82 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c83 : pass 83 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c84 : pass 84 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c85 : pass 85 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c86 : pass 86 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c87 : pass 87 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c88 : pass 88 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c89 : pass 89 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c90 : pass 90 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c91 : pass 91 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c92 : pass 92 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c93 : pass 93 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c94 : pass 94 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c95 : pass 95 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c97 : pass 97 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c98 : pass 98 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c99 : pass 99 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c100 : pass 100 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c101 : pass 101 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c102 : pass 102 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c103 : pass 103 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c104 : pass 104 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c105 : pass 105 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c106 : pass 106 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c107 : pass 107 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c108 : pass 108 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c109 : pass 109 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c110 : pass 110 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c111 : pass 111 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c113 : pass 113 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c114 : pass 114 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c115 : pass 115 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c116 : pass 116 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c117 : pass 117 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c118 : pass 118 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c119 : pass 119 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c120 : pass 120 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c121 : pass 121 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c122 : pass 122 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c123 : pass 123 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c124 : pass 124 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c125 : pass 125 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c126 : pass 126 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c127 : pass 127 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c129 : pass 129 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c130 : pass 130 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c131 : pass 131 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c132 : pass 132 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c133 : pass 133 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c134 : pass 134 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c135 : pass 135 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c136 : pass 136 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c137 : pass 137 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c138 : pass 138 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c139 : pass 139 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c140 : pass 140 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c141 : pass 141 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c142 : pass 142 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c143 : pass 143 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c145 : pass 145 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c146 : pass 146 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c147 : pass 147 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c148 : pass 148 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c149 : pass 149 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c150 : pass 150 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c151 : pass 151 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c152 : pass 152 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c153 : pass 153 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c154 : pass 154 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c155 : pass 155 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c156 : pass 156 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c157 : pass 157 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c158 : pass 158 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c159 : pass 159 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c161 : pass 161 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c162 : pass 162 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c163 : pass 163 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c164 : pass 164 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c165 : pass 165 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c166 : pass 166 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c167 : pass 167 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c168 : pass 168 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c169 : pass 169 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c170 : pass 170 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c171 : pass 171 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c172 : pass 172 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c173 : pass 173 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c174 : pass 174 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c175 : pass 175 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c177 : pass 177 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c178 : pass 178 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c179 : pass 179 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c180 : pass 180 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c181 : pass 181 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c182 : pass 182 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c183 : pass 183 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c184 : pass 184 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c185 : pass 185 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c186 : pass 186 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c187 : pass 187 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c188 : pass 188 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c189 : pass 189 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c190 : pass 190 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c191 : pass 191 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c193 : pass 193 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c194 : pass 194 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c195 : pass 195 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c196 : pass 196 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c197 : pass 197 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c198 : pass 198 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c199 : pass 199 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c200 : pass 200 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c201 : pass 201 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c202 : pass 202 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c203 : pass 203 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c204 : pass 204 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c205 : pass 205 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c206 : pass 206 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c207 : pass 207 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c209 : pass 209 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c210 : pass 210 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c211 : pass 211 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c212 : pass 212 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c213 : pass 213 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c214 : pass 214 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c215 : pass 215 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c216 : pass 216 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c217 : pass 217 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c218 : pass 218 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c219 : pass 219 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c220 : pass 220 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c221 : pass 221 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c222 : pass 222 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c223 : pass 223 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c225 : pass 225 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c226 : pass 226 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c227 : pass 227 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c228 : pass 228 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c229 : pass 229 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c230 : pass 230 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c231 : pass 231 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c232 : pass 232 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c233 : pass 233 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c234 : pass 234 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c235 : pass 235 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c236 : pass 236 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c237 : pass 237 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c238 : pass 238 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c239 : pass 239 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c241 : pass 241 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c242 : pass 242 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c243 : pass 243 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c244 : pass 244 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c245 : pass 245 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c246 : pass 246 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c247 : pass 247 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c248 : pass 248 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c249 : pass 249 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c250 : pass 250 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c251 : pass 251 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c252 : pass 252 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c253 : pass 253 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c254 : pass 254 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem c255 : pass 255 := by decide +kernel
private theorem certified : ∀ r : ℕ, r < 256 → r%16 ≠ 0 → pass r
  | 0 => by decide
  | 1 => fun _ _ => c1
  | 2 => fun _ _ => c2
  | 3 => fun _ _ => c3
  | 4 => fun _ _ => c4
  | 5 => fun _ _ => c5
  | 6 => fun _ _ => c6
  | 7 => fun _ _ => c7
  | 8 => fun _ _ => c8
  | 9 => fun _ _ => c9
  | 10 => fun _ _ => c10
  | 11 => fun _ _ => c11
  | 12 => fun _ _ => c12
  | 13 => fun _ _ => c13
  | 14 => fun _ _ => c14
  | 15 => fun _ _ => c15
  | 16 => by decide
  | 17 => fun _ _ => c17
  | 18 => fun _ _ => c18
  | 19 => fun _ _ => c19
  | 20 => fun _ _ => c20
  | 21 => fun _ _ => c21
  | 22 => fun _ _ => c22
  | 23 => fun _ _ => c23
  | 24 => fun _ _ => c24
  | 25 => fun _ _ => c25
  | 26 => fun _ _ => c26
  | 27 => fun _ _ => c27
  | 28 => fun _ _ => c28
  | 29 => fun _ _ => c29
  | 30 => fun _ _ => c30
  | 31 => fun _ _ => c31
  | 32 => by decide
  | 33 => fun _ _ => c33
  | 34 => fun _ _ => c34
  | 35 => fun _ _ => c35
  | 36 => fun _ _ => c36
  | 37 => fun _ _ => c37
  | 38 => fun _ _ => c38
  | 39 => fun _ _ => c39
  | 40 => fun _ _ => c40
  | 41 => fun _ _ => c41
  | 42 => fun _ _ => c42
  | 43 => fun _ _ => c43
  | 44 => fun _ _ => c44
  | 45 => fun _ _ => c45
  | 46 => fun _ _ => c46
  | 47 => fun _ _ => c47
  | 48 => by decide
  | 49 => fun _ _ => c49
  | 50 => fun _ _ => c50
  | 51 => fun _ _ => c51
  | 52 => fun _ _ => c52
  | 53 => fun _ _ => c53
  | 54 => fun _ _ => c54
  | 55 => fun _ _ => c55
  | 56 => fun _ _ => c56
  | 57 => fun _ _ => c57
  | 58 => fun _ _ => c58
  | 59 => fun _ _ => c59
  | 60 => fun _ _ => c60
  | 61 => fun _ _ => c61
  | 62 => fun _ _ => c62
  | 63 => fun _ _ => c63
  | 64 => by decide
  | 65 => fun _ _ => c65
  | 66 => fun _ _ => c66
  | 67 => fun _ _ => c67
  | 68 => fun _ _ => c68
  | 69 => fun _ _ => c69
  | 70 => fun _ _ => c70
  | 71 => fun _ _ => c71
  | 72 => fun _ _ => c72
  | 73 => fun _ _ => c73
  | 74 => fun _ _ => c74
  | 75 => fun _ _ => c75
  | 76 => fun _ _ => c76
  | 77 => fun _ _ => c77
  | 78 => fun _ _ => c78
  | 79 => fun _ _ => c79
  | 80 => by decide
  | 81 => fun _ _ => c81
  | 82 => fun _ _ => c82
  | 83 => fun _ _ => c83
  | 84 => fun _ _ => c84
  | 85 => fun _ _ => c85
  | 86 => fun _ _ => c86
  | 87 => fun _ _ => c87
  | 88 => fun _ _ => c88
  | 89 => fun _ _ => c89
  | 90 => fun _ _ => c90
  | 91 => fun _ _ => c91
  | 92 => fun _ _ => c92
  | 93 => fun _ _ => c93
  | 94 => fun _ _ => c94
  | 95 => fun _ _ => c95
  | 96 => by decide
  | 97 => fun _ _ => c97
  | 98 => fun _ _ => c98
  | 99 => fun _ _ => c99
  | 100 => fun _ _ => c100
  | 101 => fun _ _ => c101
  | 102 => fun _ _ => c102
  | 103 => fun _ _ => c103
  | 104 => fun _ _ => c104
  | 105 => fun _ _ => c105
  | 106 => fun _ _ => c106
  | 107 => fun _ _ => c107
  | 108 => fun _ _ => c108
  | 109 => fun _ _ => c109
  | 110 => fun _ _ => c110
  | 111 => fun _ _ => c111
  | 112 => by decide
  | 113 => fun _ _ => c113
  | 114 => fun _ _ => c114
  | 115 => fun _ _ => c115
  | 116 => fun _ _ => c116
  | 117 => fun _ _ => c117
  | 118 => fun _ _ => c118
  | 119 => fun _ _ => c119
  | 120 => fun _ _ => c120
  | 121 => fun _ _ => c121
  | 122 => fun _ _ => c122
  | 123 => fun _ _ => c123
  | 124 => fun _ _ => c124
  | 125 => fun _ _ => c125
  | 126 => fun _ _ => c126
  | 127 => fun _ _ => c127
  | 128 => by decide
  | 129 => fun _ _ => c129
  | 130 => fun _ _ => c130
  | 131 => fun _ _ => c131
  | 132 => fun _ _ => c132
  | 133 => fun _ _ => c133
  | 134 => fun _ _ => c134
  | 135 => fun _ _ => c135
  | 136 => fun _ _ => c136
  | 137 => fun _ _ => c137
  | 138 => fun _ _ => c138
  | 139 => fun _ _ => c139
  | 140 => fun _ _ => c140
  | 141 => fun _ _ => c141
  | 142 => fun _ _ => c142
  | 143 => fun _ _ => c143
  | 144 => by decide
  | 145 => fun _ _ => c145
  | 146 => fun _ _ => c146
  | 147 => fun _ _ => c147
  | 148 => fun _ _ => c148
  | 149 => fun _ _ => c149
  | 150 => fun _ _ => c150
  | 151 => fun _ _ => c151
  | 152 => fun _ _ => c152
  | 153 => fun _ _ => c153
  | 154 => fun _ _ => c154
  | 155 => fun _ _ => c155
  | 156 => fun _ _ => c156
  | 157 => fun _ _ => c157
  | 158 => fun _ _ => c158
  | 159 => fun _ _ => c159
  | 160 => by decide
  | 161 => fun _ _ => c161
  | 162 => fun _ _ => c162
  | 163 => fun _ _ => c163
  | 164 => fun _ _ => c164
  | 165 => fun _ _ => c165
  | 166 => fun _ _ => c166
  | 167 => fun _ _ => c167
  | 168 => fun _ _ => c168
  | 169 => fun _ _ => c169
  | 170 => fun _ _ => c170
  | 171 => fun _ _ => c171
  | 172 => fun _ _ => c172
  | 173 => fun _ _ => c173
  | 174 => fun _ _ => c174
  | 175 => fun _ _ => c175
  | 176 => by decide
  | 177 => fun _ _ => c177
  | 178 => fun _ _ => c178
  | 179 => fun _ _ => c179
  | 180 => fun _ _ => c180
  | 181 => fun _ _ => c181
  | 182 => fun _ _ => c182
  | 183 => fun _ _ => c183
  | 184 => fun _ _ => c184
  | 185 => fun _ _ => c185
  | 186 => fun _ _ => c186
  | 187 => fun _ _ => c187
  | 188 => fun _ _ => c188
  | 189 => fun _ _ => c189
  | 190 => fun _ _ => c190
  | 191 => fun _ _ => c191
  | 192 => by decide
  | 193 => fun _ _ => c193
  | 194 => fun _ _ => c194
  | 195 => fun _ _ => c195
  | 196 => fun _ _ => c196
  | 197 => fun _ _ => c197
  | 198 => fun _ _ => c198
  | 199 => fun _ _ => c199
  | 200 => fun _ _ => c200
  | 201 => fun _ _ => c201
  | 202 => fun _ _ => c202
  | 203 => fun _ _ => c203
  | 204 => fun _ _ => c204
  | 205 => fun _ _ => c205
  | 206 => fun _ _ => c206
  | 207 => fun _ _ => c207
  | 208 => by decide
  | 209 => fun _ _ => c209
  | 210 => fun _ _ => c210
  | 211 => fun _ _ => c211
  | 212 => fun _ _ => c212
  | 213 => fun _ _ => c213
  | 214 => fun _ _ => c214
  | 215 => fun _ _ => c215
  | 216 => fun _ _ => c216
  | 217 => fun _ _ => c217
  | 218 => fun _ _ => c218
  | 219 => fun _ _ => c219
  | 220 => fun _ _ => c220
  | 221 => fun _ _ => c221
  | 222 => fun _ _ => c222
  | 223 => fun _ _ => c223
  | 224 => by decide
  | 225 => fun _ _ => c225
  | 226 => fun _ _ => c226
  | 227 => fun _ _ => c227
  | 228 => fun _ _ => c228
  | 229 => fun _ _ => c229
  | 230 => fun _ _ => c230
  | 231 => fun _ _ => c231
  | 232 => fun _ _ => c232
  | 233 => fun _ _ => c233
  | 234 => fun _ _ => c234
  | 235 => fun _ _ => c235
  | 236 => fun _ _ => c236
  | 237 => fun _ _ => c237
  | 238 => fun _ _ => c238
  | 239 => fun _ _ => c239
  | 240 => by decide
  | 241 => fun _ _ => c241
  | 242 => fun _ _ => c242
  | 243 => fun _ _ => c243
  | 244 => fun _ _ => c244
  | 245 => fun _ _ => c245
  | 246 => fun _ _ => c246
  | 247 => fun _ _ => c247
  | 248 => fun _ _ => c248
  | 249 => fun _ _ => c249
  | 250 => fun _ _ => c250
  | 251 => fun _ _ => c251
  | 252 => fun _ _ => c252
  | 253 => fun _ _ => c253
  | 254 => fun _ _ => c254
  | 255 => fun _ _ => c255
  | r+256 => by omega

end Cover349

theorem OMA.solution : OMA.R_oeis_a349661_R1_H2_R1.H1 := by
  intro n low hi hn
  let r := n % 256
  let j := n / 256
  have hr : r < Cover349.modulus := Nat.mod_lt _ (by decide)
  have eq : n = Cover349.modulus*j+r := by dsimp [r,j,Cover349.modulus]; omega
  have non : r%16≠0 := by dsimp [r]; omega
  have cert := Cover349.certified r hr non
  obtain hit|hit := Cover349.union_hit cert (Cover349.desired_hit hr low hi eq)
  · exact eq ▸ Cover349.mainBits_sound hr hit
  · exact eq ▸ Cover349.exc_sound r (Cover349.extra r).1 (Cover349.extra r).2 j hit
