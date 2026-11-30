import A24Finite
import A24Squares

/-! The remaining product equation and the interval for the least unassigned power. -/
namespace Erdos1052.Fifth73.Search
open Finset

def residualInvariant (n : ℕ) (R : Finset ℕ) (s : State) : Prop :=
  R.card = s.slots ∧ 0<s.den ∧ s.num * R.prod (powerAt n) =
    s.den * R.prod (fun p => powerAt n p + 1)

theorem first_residual {n : ℕ} (c : Case n) (t : Profile) :
    residualInvariant n ((remaining n).erase 29) (initial t) := by
  obtain ⟨e29,_⟩ := compulsory_squares c
  have h29 : 29 ∈ remaining n := by
    refine Finset.mem_sdiff.mpr ⟨?_,by decide⟩
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,e29]; decide
  have y : powerAt n 29=841 := by rw [powerAt,e29]; decide
  have eq := remaining_identity c
  rw [← Finset.prod_erase_mul _ _ h29,← Finset.prod_erase_mul _ (fun p => 1+powerAt n p) h29,y] at eq
  simp only [Nat.add_comm 1] at eq
  refine ⟨by rw [Finset.card_erase_of_mem h29,remaining_card c]; rfl,
    by change 0 < 128*74*(2^24+1)*842; decide,?_⟩
  change (2*65*73*2^24*841)*_=(128*74*(2^24+1)*842)*_
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<21)
  calc
    _ = 2*denCore*(((remaining n).erase 29).prod (powerAt n)*841) := by unfold denCore; ring
    _ = _ := eq
    _ = _ := by unfold numCore; ring

theorem residual_erase {n p e : ℕ} {R : Finset ℕ} {s : State} (h : residualInvariant n R s)
    (hp : p ∈ R) (he : n.factorization p = e) (after : ℕ) :
    residualInvariant n (R.erase p) (setExact s p e after) := by
  obtain ⟨card,pos,eq⟩ := h
  refine ⟨by simp [Finset.card_erase_of_mem hp,card,setExact],
    Nat.mul_pos pos (Nat.succ_pos _),?_⟩
  rw [← Finset.prod_erase_mul _ _ hp,← Finset.prod_erase_mul _ (fun x => powerAt n x+1) hp] at eq
  have y : powerAt n p=p^e := by simp [powerAt,he]
  simpa only [setExact,y,mul_assoc,mul_left_comm,mul_comm] using eq

theorem residual_terminal {n : ℕ} {R : Finset ℕ} {s : State}
    (h : residualInvariant n R s) (positive : ∀ p ∈ R, 0<powerAt n p) :
    (s.num ≤ s.den ∨ s.slots=0) → s.num=s.den ∧ s.slots=0 := by
  obtain ⟨card,den,eq⟩ := h
  intro cut
  by_cases empty : R=∅
  · subst R; simpa using And.intro eq card.symm
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have count := Finset.card_pos.mpr ⟨p,hp⟩
  have num : s.num ≤ s.den := cut.resolve_right (by omega)
  have lt : R.prod (powerAt n) < R.prod (fun x => powerAt n x+1) :=
    Finset.prod_lt_prod (fun x hx => positive x hx) (fun _ _ => Nat.le_succ _) ⟨p,hp,Nat.lt_succ_self _⟩
  have contra := (Nat.mul_le_mul_right (R.prod (powerAt n)) num).trans_lt
    (Nat.mul_lt_mul_of_pos_left lt den)
  omega

theorem least_in_interval {n p : ℕ} {R : Finset ℕ} {s : State}
    (h : residualInvariant n R s) (hp : p ∈ R) (least : ∀ q ∈ R, powerAt n p ≤ powerAt n q)
    (positive : ∀ q ∈ R, 0 < powerAt n q) (gap : s.den < s.num)
    (prev : s.after < powerAt n p) :
    max (s.after+1) ((s.den+(s.num-s.den)-1)/(s.num-s.den)) ≤ powerAt n p ∧
    powerAt n p ≤ s.slots*s.num/(s.num-s.den)-1 := by
  obtain ⟨card,den,eq⟩ := h
  let xs := R.toList.map (powerAt n)
  have len : xs.length = s.slots := by simpa [xs] using card
  have vals : xs.prod = R.prod (powerAt n) := by simp [xs]
  have increments : (xs.map (·+1)).prod = R.prod (fun q => powerAt n q+1) := by simp [xs,Function.comp_def]
  have small (z) (hz : z ∈ xs) : powerAt n p ≤ z := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact least q (by simpa using hq)
  have ub := least_component_upper s.num s.den (powerAt n p) xs (by rwa [vals,increments]) small
  rw [len] at ub
  have pos : 0 < (R.erase p).prod (powerAt n) :=
    Finset.prod_pos fun q hq => positive q (Finset.mem_erase.mp hq).2
  rw [← Finset.prod_erase_mul _ _ hp,← Finset.prod_erase_mul _ (fun x => powerAt n x+1) hp] at eq
  let ys := (R.erase p).toList.map (powerAt n)
  have lb := component_lower s.num s.den (powerAt n p) ys (by simpa [ys] using pos)
    (by simpa [ys,Function.comp_def,mul_comm,mul_assoc,mul_left_comm] using eq)
  have gpos : 0 < s.num-s.den := by omega
  have split : s.num = s.den + (s.num-s.den) := by omega
  have ub' : (powerAt n p+1)*(s.num-s.den) ≤ s.slots*s.num := by
    conv at ub => lhs; rw [split,Nat.mul_add]
    omega
  have lb' : s.den ≤ powerAt n p*(s.num-s.den) := by
    conv at lb => rhs; rw [split,Nat.add_mul]
    rw [Nat.mul_succ] at lb
    simpa only [Nat.mul_comm (powerAt n p)] using
      (show s.den ≤ (s.num-s.den)*powerAt n p by omega)
  constructor
  · apply max_le (by omega)
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul gpos).mpr
    rw [Nat.succ_mul]
    omega
  · have hu := (Nat.le_div_iff_mul_le gpos).mpr ub'
    omega

end Erdos1052.Fifth73.Search
