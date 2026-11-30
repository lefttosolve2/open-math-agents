import A24Finite

/-! Integer evaluation of the product bound, without intermediate gcds. -/
namespace Erdos1052.Fifth73.Search

structure PositiveFraction where
  num : ℕ
  den : ℕ
  numPos : 0 < num
  denPos : 0 < den

namespace PositiveFraction
def value (r : PositiveFraction) : ℚ := (r.num:ℚ)/r.den
def unit : PositiveFraction := ⟨1,1,by decide,by decide⟩
def times (r s : PositiveFraction) : PositiveFraction :=
  ⟨r.num*s.num,r.den*s.den,Nat.mul_pos r.numPos s.numPos,Nat.mul_pos r.denPos s.denPos⟩
def divideBy (r s : PositiveFraction) : PositiveFraction :=
  ⟨r.num*s.den,r.den*s.num,Nat.mul_pos r.numPos s.denPos,Nat.mul_pos r.denPos s.numPos⟩
def power (r : PositiveFraction) (k : ℕ) : PositiveFraction :=
  ⟨r.num^k,r.den^k,Nat.pow_pos r.numPos,Nat.pow_pos r.denPos⟩
def atLeastOne (r : PositiveFraction) := if r.num ≤ r.den then unit else r
def block : ℕ → PositiveFraction
  | 0 => unit
  | v+1 => ⟨v+2,v+1,by omega,by omega⟩
def product {α} (f : α → PositiveFraction) : List α → PositiveFraction
  | [] => unit
  | x::xs => (f x).times (product f xs)

theorem value_unit : unit.value=1 := by simp [value,unit]
theorem value_times (r s : PositiveFraction) : (r.times s).value=r.value*s.value := by
  simp only [times,value,Nat.cast_mul,div_mul_div_comm]
theorem value_over (r s : PositiveFraction) : (r.divideBy s).value=r.value/s.value := by
  simp only [divideBy,value,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
theorem value_power (r : PositiveFraction) (k : ℕ) : (r.power k).value=r.value^k := by
  simp [power,value,div_pow]
theorem value_atLeastOne (r : PositiveFraction) : r.atLeastOne.value=max 1 r.value := by
  have hp : (0:ℚ) < r.den := by exact_mod_cast r.denPos
  have comp : r.value ≤ 1 ↔ r.num ≤ r.den := by
    rw [value,div_le_iff₀ hp,one_mul,Nat.cast_le]
  unfold atLeastOne
  split_ifs with h
  · rw [value_unit,max_eq_left (comp.mpr h)]
  · rw [max_eq_right (le_of_not_ge (fun hb => h (comp.mp hb)))]
theorem value_block (v : ℕ) : (block v).value=ratio v := by
  cases v with
  | zero => simp [block,value_unit,ratio]
  | succ v =>
    have nz : (v:ℚ)+1 ≠ 0 := by positivity
    simp only [block,value,ratio,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_succ]
    field_simp
    <;> ring
theorem value_product {α} (f : α → PositiveFraction) (xs : List α) :
    (product f xs).value=(xs.map (fun x => (f x).value)).prod := by
  induction xs with
  | nil => simp [product,value_unit]
  | cons x xs ih => simp [product,value_times,ih]
end PositiveFraction

def fractionEnvelope (s : State) (must : List ℕ) (free large : ℕ) : PositiveFraction :=
  let a := PositiveFraction.block (pivotFloor s must free large)
  let f := fun p => PositiveFraction.block (leastPower s p)
  ((PositiveFraction.product f must).times ((PositiveFraction.block (largeFloor s)).power large)).times
    ((a.power (free-large)).times (PositiveFraction.product
      (fun p => ((f p).divideBy a).atLeastOne) (optionalSmall s must)))

theorem fractionEnvelope_value (s : State) (must : List ℕ) (free large : ℕ) :
    (fractionEnvelope s must free large).value = pivotEnvelope s must free large := by
  simp only [fractionEnvelope,pivotEnvelope,PositiveFraction.value_times,PositiveFraction.value_power,
    PositiveFraction.value_product,PositiveFraction.value_atLeastOne,PositiveFraction.value_over,
    PositiveFraction.value_block]

def rejectsProduct (s : State) (must : List ℕ) (free large : ℕ) : Bool :=
  let r := fractionEnvelope s must free large
  s.den != 0 && decide (r.num*s.den < s.num*r.den)

theorem rejectsProduct_eq (s : State) (must : List ℕ) (free large : ℕ) :
    rejectsProduct s must free large =
      decide ((s.num:ℚ)/s.den > pivotEnvelope s must free large) := by
  let r := fractionEnvelope s must free large
  have hd : (0:ℚ)<r.den := by exact_mod_cast r.denPos
  have hn : (0:ℚ)<r.num := by exact_mod_cast r.numPos
  rw [← fractionEnvelope_value]
  change (s.den != 0 && decide (r.num*s.den < s.num*r.den)) =
    decide (r.value < (s.num:ℚ)/s.den)
  by_cases z : s.den=0
  · simp [z,PositiveFraction.value,not_lt_of_ge (div_nonneg hn.le hd.le)]
  · have hs : (0:ℚ)<s.den := by exact_mod_cast Nat.pos_of_ne_zero z
    have cmp : r.value < (s.num:ℚ)/s.den ↔ r.num*s.den < s.num*r.den := by
      rw [PositiveFraction.value,div_lt_div_iff₀ hd hs]
      exact_mod_cast Iff.rfl
    simp [z,cmp]
end Erdos1052.Fifth73.Search
