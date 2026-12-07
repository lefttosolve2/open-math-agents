import OMAStatements.S_mo_456293

/-!
In dimension eight the points 4e, 2e, 0 on a coordinate axis violate the
triangle inequality. Splitting the walk into four planar walks gives both
exact counts and a summable upper bound. The integer tables certify two
finite Green function sums by kernel reduction of their recurrences.
-/

/-! Interleaving two alphabets of steps. -/

/-! Counts of words whose letters move in separate coordinate groups. -/
namespace OMA.S_mo_456293.Interleave

open Finset

variable {A B M N : Type*} [Fintype A] [Fintype B]
variable [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]

/-- Number of length-`k` words with the specified total step. -/
def countWords (f : A → M) (k : ℕ) (x : M) : ℕ :=
  (univ.filter (fun w : Fin k → A => ∑ i, f (w i) = x)).card

/-- Relabeling the alphabet and embedding its steps preserves endpoint counts. -/
theorem countWords_congr (f : A → M) (g : B → N) (a : A ≃ B)
    (e : M →+ N) (he : Function.Injective e) (h : ∀ t, e (f t) = g (a t))
    (k : ℕ) (x : M) : countWords f k x = countWords g k (e x) := by
  classical
  apply Finset.card_bij (fun (u : Fin k → A) _ i => a (u i))
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    simp only [← h, ← map_sum, hu]
  · intro u _ v _ huv
    exact funext (fun i => a.injective (congrFun huv i))
  · intro v hv
    refine ⟨fun i => a.symm (v i), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      apply he
      simpa only [map_sum, h, Equiv.apply_symm_apply] using hv
    · funext i
      exact a.apply_symm_apply (v i)

private noncomputable def stepPoly (f : A → M) : AddMonoidAlgebra ℕ M :=
  ∑ a, AddMonoidAlgebra.single (f a) 1

omit [DecidableEq M] in
private theorem stepPoly_pow (f : A → M) (k : ℕ) :
    stepPoly f ^ k = ∑ w : Fin k → A, AddMonoidAlgebra.single (∑ i, f (w i)) 1 := by
  classical
  simp [stepPoly, Fintype.sum_pow, AddMonoidAlgebra.prod_single]

private theorem coeff_stepPoly_pow (f : A → M) (k : ℕ) (x : M) :
    (stepPoly f ^ k).coeff x = countWords f k x := by
  classical
  simp [stepPoly_pow, countWords, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem coeff_separate (f : A → M) (g : B → N) (i j : ℕ) (x : M) (y : N) :
    (stepPoly (fun a => (f a, (0 : N))) ^ i *
     stepPoly (fun b => ((0 : M), g b)) ^ j).coeff (x,y) =
      countWords f i x * countWords g j y := by
  classical
  rw [stepPoly_pow, stepPoly_pow, Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, one_mul]
  rw [← coeff_stepPoly_pow f, ← coeff_stepPoly_pow g, stepPoly_pow, stepPoly_pow]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hu : (∑ i, f (u i)) = x <;> by_cases hv : (∑ i, g (v i)) = y <;>
    simp [← prod_mk_sum, hu, hv]

/-- The positions of the first group's letters account for the binomial factor. -/
theorem countWords_sum (f : A → M) (g : B → N) (k : ℕ) (x : M) (y : N) :
    countWords (Sum.elim (fun a => (f a, (0 : N))) (fun b => ((0 : M), g b))) k (x,y) =
      ∑ j ∈ range (k + 1), k.choose j * countWords f j x * countWords g (k - j) y := by
  classical
  rw [← coeff_stepPoly_pow]
  have h : stepPoly (Sum.elim (fun a => (f a, (0 : N))) (fun b => ((0 : M), g b))) =
      stepPoly (fun a => (f a, (0 : N))) + stepPoly (fun b => ((0 : M), g b)) := by
    simp [stepPoly, Fintype.sum_sum_type]
  rw [h, add_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_mul_single_zero, coeff_separate]
  ac_rfl

end OMA.S_mo_456293.Interleave

/-! Counting two-dimensional walks after the coordinate change (x+y,x-y). -/

namespace OMA.S_mo_456293.PairWalk

open Finset

lemma central_sq_even (j : ℕ) :
    (2 * j + 1) * j.centralBinom ^ 2 ≤ 16 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (j+1)^2)
    calc
      (j+1)^2 * ((2*(j+1)+1) * (j+1).centralBinom^2) =
          (2*j+3) * ((j+1) * (j+1).centralBinom)^2 := by ring
      _ = (2*j+3) * (2*(2*j+1)*j.centralBinom)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
      _ ≤ ((j+1)^2 * 16) * ((2*j+1) * j.centralBinom^2) := by
        nlinarith only [Nat.zero_le ((2*j+1)*j.centralBinom^2)]
      _ ≤ ((j+1)^2 * 16) * 16^j := Nat.mul_le_mul_left _ ih
      _ = (j+1)^2 * 16^(j+1) := by ring

lemma middle_sq_bound (k : ℕ) :
    (k+1) * (k.choose (k/2))^2 ≤ 4^k := by
  let j := k/2
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hk : k = 2*j := by dsimp [j]; omega
    change (k+1) * (k.choose j)^2 ≤ 4^k
    rw [hk, pow_mul]
    exact central_sq_even j
  · have hk : k = 2*j+1 := by dsimp [j]; omega
    have hrel : (j+1).centralBinom = 2 * (2*j+1).choose j := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul (j+1), ← Nat.add_assoc,
        Nat.choose_succ_succ' (j+1+j) j, Nat.choose_symm_add]
      ring
    have hi := central_sq_even (j+1)
    rw [hrel, pow_succ 16 j] at hi
    change (k+1) * (k.choose j)^2 ≤ 4^k
    rw [hk, pow_succ 4 (2*j), pow_mul]
    norm_num at *
    nlinarith only [hi, Nat.zero_le (((2*j+1).choose j)^2)]
end OMA.S_mo_456293.PairWalk

namespace OMA.S_mo_456293.PairWalk

open Finset OMA.S_mo_456293.Interleave

def signStep (b : Bool) : ℤ := if b then 1 else -1

def signCount (k : ℕ) (x : ℤ) : ℕ :=
  if 0 ≤ (k:ℤ)+x ∧ ((k:ℤ)+x) % 2 = 0 then k.choose (((k:ℤ)+x).toNat/2) else 0

def boolSubset (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun w := univ.filter fun i => w i = true
  invFun s := fun i => decide (i ∈ s)
  left_inv w := by funext i; simp
  right_inv s := by ext i; simp

lemma sum_signStep (k : ℕ) (w : Fin k → Bool) :
    ∑ i, signStep (w i) = 2 * (((boolSubset k w).card : ℕ):ℤ) - k := by
  have h (i : Fin k) : signStep (w i) = 2 * (if w i = true then (1:ℤ) else 0) - 1 := by
    cases hi : w i <;> simp [signStep]
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum]
  simp [boolSubset]

lemma countWords_sign (k : ℕ) (x : ℤ) : countWords signStep k x = signCount k x := by
  classical
  unfold signCount
  split_ifs with h
  · let j := ((k:ℤ)+x).toNat/2
    have hj : 2 * (j:ℤ) = (k:ℤ) + x := by dsimp [j]; omega
    change _ = k.choose j
    trans (univ.powersetCard j : Finset (Finset (Fin k))).card
    · unfold countWords
      apply card_equiv (boolSubset k)
      intro w
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, sum_signStep]
      omega
    · simp [card_powersetCard]
  · unfold countWords
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w _
    rw [sum_signStep]
    omega

def pairStep (s : Bool × Bool) : ℤ × ℤ := (signStep s.1, signStep s.2)

lemma countWords_pair (k : ℕ) (x y : ℤ) :
    countWords pairStep k (x,y) = signCount k x * signCount k y := by
  classical
  rw [← countWords_sign, ← countWords_sign]
  unfold countWords
  rw [← card_product]
  apply card_equiv (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Bool) (fun _ => Bool))
  intro w
  simp [pairStep, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Equiv.arrowProdEquivProdArrow]

lemma signCount_le_middle (k : ℕ) (x : ℤ) : signCount k x ≤ k.choose (k/2) := by
  unfold signCount
  split_ifs
  · apply Nat.choose_le_middle
  · exact Nat.zero_le _

end OMA.S_mo_456293.PairWalk

namespace OMA.S_mo_456293.PairWalk
open OMA.S_mo_456293.Interleave

def diamondStep (s : Bool × Bool) : ℤ × ℤ :=
  if s.1 then (0, signStep s.2) else (signStep s.2, 0)

def plusMinus : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun z := (z.1+z.2, z.1-z.2)
  map_zero' := by decide
  map_add' a b := by ext <;> simp <;> ring

def rotateLetters : (Bool × Bool) ≃ (Bool × Bool) where
  toFun s := (s.2, if s.1 then !s.2 else s.2)
  invFun s := (!(s.1 == s.2), s.1)
  left_inv := by decide
  right_inv := by decide

lemma countWords_diamond (k : ℕ) (x y : ℤ) :
    countWords diamondStep k (x,y) = signCount k (x+y) * signCount k (x-y) := by
  have hin : Function.Injective plusMinus := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a.1+a.2 = b.1+b.2 at h1
    change a.1-a.2 = b.1-b.2 at h2
    exact Prod.ext (by omega) (by omega)
  have hs : ∀ t, plusMinus (diamondStep t) = pairStep (rotateLetters t) := by decide
  rw [countWords_congr diamondStep pairStep rotateLetters plusMinus hin hs k (x,y)]
  exact countWords_pair k (x+y) (x-y)

lemma diamond_bound (k : ℕ) (x y : ℤ) :
    (k+1) * countWords diamondStep k (x,y) ≤ 4^k := by
  rw [countWords_diamond]
  calc
    _ ≤ (k+1) * (k.choose (k/2) * k.choose (k/2)) := by
      gcongr <;> apply signCount_le_middle
    _ ≤ 4^k := by simpa [sq] using middle_sq_bound k
end OMA.S_mo_456293.PairWalk

namespace OMA.S_mo_456293.PairWalk
open OMA.S_mo_456293.Interleave

def axisLetters : (Fin 2 × Bool) ≃ (Bool × Bool) where
  toFun s := (decide (s.1 ≠ 0), s.2)
  invFun s := ((if s.1 then 1 else 0), s.2)
  left_inv := by decide
  right_inv := by decide

def coordsTwo : (Fin 2 → ℤ) →+ (ℤ × ℤ) where
  toFun x := (x 0, x 1)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma walks_two (k : ℕ) (v : Fin 2 → ℤ) :
    walks 2 k v = signCount k (v 0 + v 1) * signCount k (v 0 - v 1) := by
  have hin : Function.Injective coordsTwo := by
    intro a b h
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hs : ∀ t, coordsTwo (step t) = diamondStep (axisLetters t) := by decide
  change countWords step k v = _
  rw [countWords_congr step diamondStep axisLetters coordsTwo hin hs]
  exact countWords_diamond k (v 0) (v 1)

lemma walks_two_axis (k : ℕ) (z : ℤ) :
    walks 2 k (Pi.single 0 z) = (signCount k z)^2 := by
  rw [walks_two]
  simp [Pi.single_eq_of_ne, sq]

lemma walks_two_bound (k : ℕ) (z : ℤ) :
    (k+1) * walks 2 k (Pi.single 0 z) ≤ 4^k := by
  rw [walks_two_axis]
  exact (Nat.mul_le_mul_left (k+1) (Nat.pow_le_pow_left (signCount_le_middle k z) 2)).trans
    (middle_sq_bound k)

end OMA.S_mo_456293.PairWalk

/-! A factorial upper bound for the convolution of four planar walks. -/

namespace OMA.S_mo_456293.ConvolutionBound

open Finset

def bc (u v : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ range (k + 1), k.choose j * u j * v (k-j)

private theorem shifted_choose_sum (k r : ℕ) :
    (∑ j ∈ range (k+1), (k+2*r).choose (r+j)) ≤ 2^(k+2*r) := by
  let f := (k+2*r).choose
  change (∑ j ∈ range (k+1), f (r+j)) ≤ _
  have h : (∑ j ∈ range (k+1), f (r+j)) ≤ ∑ j ∈ range (r+(k+1)), f j := by
    rw [sum_range_add f r (k+1)]
    exact Nat.le_add_left _ _
  refine h.trans ?_
  rw [← Nat.sum_range_choose]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by simp)

private theorem pair_bound (u v : ℕ → ℕ) (r A B R : ℕ)
    (hu : ∀ j, (j+r).factorial * u j ≤ A * R^j * j.factorial)
    (hv : ∀ j, (j+r).factorial * v j ≤ B * R^j * j.factorial) (k : ℕ) :
    (k+2*r).factorial * bc u v k ≤ (A*B*2^(2*r))*(2*R)^k*k.factorial := by
  unfold bc
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (k+1), (k+2*r).choose (r+j) * (A*B*R^k*k.factorial) := by
      apply sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      have hf := Nat.choose_mul_factorial_mul_factorial (show r+j ≤ k+2*r by omega)
      rw [show k+2*r-(r+j) = (k-j)+r by omega, Nat.add_comm r j] at hf
      have hprod := Nat.mul_le_mul (hu j) (hv (k-j))
      calc
        _ = ((k+2*r).choose (r+j) * k.choose j) *
            (((j+r).factorial * u j) * (((k-j)+r).factorial * v (k-j))) := by
              rw [← hf, Nat.add_comm r j]
              ac_rfl
        _ ≤ ((k+2*r).choose (r+j) * k.choose j) *
            ((A*R^j*j.factorial)*(B*R^(k-j)*(k-j).factorial)) := Nat.mul_le_mul_left _ hprod
        _ = (k+2*r).choose (r+j) * (A*B*(R^j*R^(k-j))*
            (k.choose j*j.factorial*(k-j).factorial)) := by ac_rfl
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjk, Nat.choose_mul_factorial_mul_factorial hjk]
    _ = (∑ j ∈ range (k+1), (k+2*r).choose (r+j)) * (A*B*R^k*k.factorial) :=
      (sum_mul ..).symm
    _ ≤ 2^(k+2*r) * (A*B*R^k*k.factorial) := Nat.mul_le_mul_right _ (shifted_choose_sum k r)
    _ = _ := by rw [pow_add, mul_pow]; ring

private theorem one_bound (u : ℕ → ℕ) (hu : ∀ j, (j+1)*u j ≤ 4^j) (j : ℕ) :
    (j+1).factorial * u j ≤ 1*4^j*j.factorial := by
  simpa [Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    Nat.mul_le_mul_right j.factorial (hu j)

theorem fourfold (u v w z : ℕ → ℕ)
    (hu : ∀ j, (j+1)*u j ≤ 4^j) (hv : ∀ j, (j+1)*v j ≤ 4^j)
    (hw : ∀ j, (j+1)*w j ≤ 4^j) (hz : ∀ j, (j+1)*z j ≤ 4^j) (k : ℕ) :
    (k+4).factorial * bc (bc u v) (bc w z) k ≤ 256*16^k*k.factorial := by
  exact pair_bound _ _ 2 4 4 8
    (pair_bound u v 1 1 1 4 (one_bound u hu) (one_bound v hv))
    (pair_bound w z 1 1 1 4 (one_bound w hw) (one_bound z hz)) k

end OMA.S_mo_456293.ConvolutionBound

/-! Splitting the eight-dimensional walk into four pairs of coordinates. -/

/-! Splitting lattice walks into disjoint blocks of coordinates. -/
namespace OMA.S_mo_456293.WalkSplit

open Interleave ConvolutionBound

private def splitCoords (p q : ℕ) : (Fin (p+q) → ℤ) →+ (Fin p → ℤ) × (Fin q → ℤ) where
  toFun x := (fun i => x (Fin.castAdd q i), fun i => x (Fin.natAdd p i))
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem splitCoords_injective (p q : ℕ) : Function.Injective (splitCoords p q) := by
  intro x y h
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun (congrArg Prod.fst h) j
  · exact congrFun (congrArg Prod.snd h) j

private def splitLetter (p q : ℕ) :
    Fin (p+q) × Bool ≃ ((Fin p × Bool) ⊕ (Fin q × Bool)) :=
  (finSumFinEquiv.symm.prodCongr (Equiv.refl Bool)).trans (Equiv.sumProdDistrib ..)

private theorem split_step (p q : ℕ) (t : Fin (p+q) × Bool) :
    splitCoords p q (step t) =
      Sum.elim (fun a : Fin p × Bool => (step a, (0 : Fin q → ℤ)))
        (fun b : Fin q × Bool => ((0 : Fin p → ℤ), step b)) (splitLetter p q t) := by
  have disj (i : Fin p) (j : Fin q) : Fin.castAdd q i ≠ Fin.natAdd p j := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = p + j.val at hv
    omega
  obtain ⟨i,b⟩ := t
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · apply Prod.ext <;> funext l <;>
      simp [splitCoords, splitLetter, step, Pi.single_apply, Ne.symm (disj _ _)]
  · apply Prod.ext <;> funext l <;>
      simp [splitCoords, splitLetter, step, Pi.single_apply, disj]

/-- Interleaving the projected paths gives the exact count in the combined lattice. -/
theorem walks_append (p q k : ℕ) (x : Fin p → ℤ) (y : Fin q → ℤ) :
    walks (p+q) k (Fin.append x y) =
      bc (fun j => walks p j x) (fun j => walks q j y) k := by
  let g := Sum.elim (fun a : Fin p × Bool => (step a, (0 : Fin q → ℤ)))
    (fun b : Fin q × Bool => ((0 : Fin p → ℤ), step b))
  have hxy : splitCoords p q (Fin.append x y) = (x,y) := by
    apply Prod.ext <;> funext i <;> simp [splitCoords]
  change countWords step k (Fin.append x y) = _
  rw [countWords_congr step g (splitLetter p q) (splitCoords p q)
    (splitCoords_injective p q) (split_step p q), hxy]
  exact countWords_sum step step k x y

private theorem axis_four (z : ℤ) : (Pi.single 0 z : Fin 4 → ℤ) =
    Fin.append (Pi.single 0 z : Fin 2 → ℤ) (Pi.single 0 0 : Fin 2 → ℤ) := by
  funext i
  fin_cases i <;> rfl

private theorem axis_eight (z : ℤ) : (Pi.single 0 z : Fin 8 → ℤ) =
    Fin.append (Pi.single 0 z : Fin 4 → ℤ) (Pi.single 0 0 : Fin 4 → ℤ) := by
  funext i
  fin_cases i <;> rfl

theorem walks_four_axis (k : ℕ) (z : ℤ) : walks 4 k (Pi.single 0 z) =
    bc (fun j => walks 2 j (Pi.single 0 z)) (fun j => walks 2 j (Pi.single 0 0)) k := by
  rw [axis_four]
  exact walks_append 2 2 k _ _

theorem walks_eight_axis (k : ℕ) (z : ℤ) : walks 8 k (Pi.single 0 z) =
    bc (bc (fun j => walks 2 j (Pi.single 0 z)) (fun j => walks 2 j (Pi.single 0 0)))
       (bc (fun j => walks 2 j (Pi.single 0 0)) (fun j => walks 2 j (Pi.single 0 0))) k := by
  rw [axis_eight, walks_append 4 4]
  simp_rw [walks_four_axis]

end OMA.S_mo_456293.WalkSplit

/-! Telescoping the Green function tail and testing the three collinear points. -/

namespace OMA.S_mo_456293.GreenBounds

open Finset

noncomputable def envelope (k : ℕ) : ℝ :=
  256 / (3 * ((k:ℝ)+1) * ((k:ℝ)+2) * ((k:ℝ)+3))

lemma envelope_nonneg (k : ℕ) : 0 ≤ envelope k := by
  unfold envelope
  positivity

lemma to_difference (c : ℕ → ℕ)
    (h : ∀ k, (k+4).factorial * c k ≤ 256 * 16^k * k.factorial) (k : ℕ) :
    (c k : ℝ) / 16^k ≤ envelope k - envelope (k+1) := by
  have hk := h k
  simp only [Nat.factorial_succ] at hk
  have hr : (((k:ℝ)+4)*((k:ℝ)+3)*((k:ℝ)+2)*((k:ℝ)+1)*(k.factorial:ℝ)) * (c k:ℝ)
      ≤ 256 * (16:ℝ)^k * k.factorial := by
    have t : (↑((k+4) * ((k+3) * ((k+2) * ((k+1) * k.factorial))) * c k):ℝ) ≤
        ↑(256 * 16^k * k.factorial) := by exact_mod_cast hk
    push_cast at t
    linarith only [t]
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hr' : (((k:ℝ)+4)*((k:ℝ)+3)*((k:ℝ)+2)*((k:ℝ)+1)) * (c k:ℝ) ≤ 256 * (16:ℝ)^k :=
    (mul_le_mul_iff_left₀ hf).mp (by linarith only [hr])
  have hd : 0 < ((k:ℝ)+4)*((k:ℝ)+3)*((k:ℝ)+2)*((k:ℝ)+1) := by positivity
  calc
    _ ≤ 256 / (((k:ℝ)+4)*((k:ℝ)+3)*((k:ℝ)+2)*((k:ℝ)+1)) := by
      apply (div_le_div_iff₀ (by positivity) hd).mpr
      linarith only [hr']
    _ = _ := by
      unfold envelope
      push_cast
      have h1 : (k:ℝ)+1 ≠ 0 := by positivity
      have h2 : (k:ℝ)+2 ≠ 0 := by positivity
      have h3 : (k:ℝ)+3 ≠ 0 := by positivity
      have h4 : (k:ℝ)+4 ≠ 0 := by positivity
      ring_nf
      field_simp
      ring_nf

lemma partial_bound {f : ℕ → ℝ} (h : ∀ k, f k ≤ envelope k - envelope (k+1))
    (start n : ℕ) :
    ∑ i ∈ range n, f (i+start) ≤ envelope start - envelope (n+start) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hn := h (n+start)
    rw [Nat.succ_add, Nat.succ_eq_add_one]
    linarith

lemma tail_bound {f : ℕ → ℝ} (hn : ∀ k, 0 ≤ f k)
    (h : ∀ k, f k ≤ envelope k - envelope (k+1)) (start : ℕ) :
    ∑' i : ℕ, f (i+start) ≤ envelope start := by
  apply Real.tsum_le_of_sum_range_le (fun i => hn _)
  intro n
  exact (partial_bound h start n).trans (sub_le_self _ (envelope_nonneg _))

lemma summable_of_bound {f : ℕ → ℝ} (hn : ∀ k, 0 ≤ f k)
    (h : ∀ k, f k ≤ envelope k - envelope (k+1)) : Summable f := by
  apply summable_of_sum_range_le hn (c := envelope 0)
  intro n
  simpa using (partial_bound h 0 n).trans (sub_le_self _ (envelope_nonneg _))

lemma green_estimates (c₂ c₄ : ℕ → ℕ)
    (h₂ : ∀ k, (k+4).factorial * c₂ k ≤ 256*16^k*k.factorial)
    (h₄ : ∀ k, (k+4).factorial * c₄ k ≤ 256*16^k*k.factorial)
    (hlo : (64/10000:ℝ) < ∑ i ∈ range 41, (c₂ i:ℝ)/16^i)
    (hhi : (∑ i ∈ range 151, (c₄ i:ℝ)/16^i) < 75/1000000)
    (hpos : 0 < c₄ 4) :
    64 * (∑' i : ℕ, (c₄ i:ℝ)/16^i) < (∑' i : ℕ, (c₂ i:ℝ)/16^i) ∧
      0 < (∑' i : ℕ, (c₄ i:ℝ)/16^i) := by
  let f₂ := fun i : ℕ => (c₂ i:ℝ)/16^i
  let f₄ := fun i : ℕ => (c₄ i:ℝ)/16^i
  have hn₂ (i : ℕ) : 0 ≤ f₂ i := by dsimp [f₂]; positivity
  have hn₄ (i : ℕ) : 0 ≤ f₄ i := by dsimp [f₄]; positivity
  have hs₂ := summable_of_bound hn₂ (to_difference c₂ h₂)
  have hs₄ := summable_of_bound hn₄ (to_difference c₄ h₄)
  have hlow := hs₂.sum_le_tsum (range 41) (fun i _ => hn₂ i)
  change (64/10000:ℝ) < ∑ i ∈ range 41, f₂ i at hlo
  change (∑ i ∈ range 151, f₄ i) < 75/1000000 at hhi
  have htail := tail_bound hn₄ (to_difference c₄ h₄) 151
  have henv : envelope 151 < 25/1000000 := by norm_num [envelope]
  have hsum := hs₄.sum_add_tsum_nat_add 151
  change 64 * (∑' i, f₄ i) < (∑' i, f₂ i) ∧ 0 < ∑' i, f₄ i
  constructor
  · linarith
  · have hp : 0 < f₄ 4 := by
      dsimp [f₄]
      exact div_pos (by exact_mod_cast hpos) (by positivity)
    exact hp.trans_le (hs₄.le_tsum 4 (fun i _ => hn₄ i))

def axis (m : ℤ) : Fin 8 → ℤ := Pi.single 0 m

lemma metric_fails (hcomp : 64 * G 8 (axis 4) < G 8 (axis 2))
    (hpos : 0 < G 8 (axis 4)) : ¬ (type_of% @OMA.S_mo_456293.main) := by
  intro hm
  obtain ⟨_, _, htri⟩ := hm 8 (by decide)
  have h42 : axis 4 ≠ axis 2 := by
    intro he
    simpa [axis] using congrFun he 0
  have h40 : axis 4 ≠ 0 := by
    intro he
    simpa [axis] using congrFun he 0
  have h20 : axis 2 ≠ 0 := by
    intro he
    simpa [axis] using congrFun he 0
  have hsub : axis 4 - axis 2 = axis 2 := by
    ext i
    by_cases hi : i = 0
    · subst i; simp [axis]
    · simp [axis, Pi.single_eq_of_ne hi]
  have ht := htri (axis 4) (axis 2) 0
  simp only [d, if_neg h40, if_neg h42, if_neg h20, sub_zero, hsub] at ht
  norm_num at ht
  let r : ℝ := -(1/6)
  have hmono := Real.rpow_lt_rpow_of_neg (show 0 < 64 * G 8 (axis 4) by positivity)
    hcomp (show r < 0 by norm_num [r])
  have h64 : (64:ℝ)^r = 1/2 := by
    rw [show (64:ℝ) = 2^(6:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num [r]
  rw [Real.mul_rpow (by norm_num) hpos.le, h64] at hmono
  change G 8 (axis 4) ^ r ≤ G 8 (axis 2) ^ r + G 8 (axis 2) ^ r at ht
  linarith

end OMA.S_mo_456293.GreenBounds

/-! Exact finite-sum certificates. Each table is verified from the preceding tables. -/

namespace OMA.S_mo_456293.FiniteCert

open Finset OMA.S_mo_456293.PairWalk OMA.S_mo_456293.ConvolutionBound

def u (v : ℤ) (j : ℕ) : ℕ := (signCount j v)^2

def c (k : ℕ) (v : ℤ) : ℕ := bc (bc (u v) (u 0)) (bc (u 0) (u 0)) k

private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

private lemma accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [accum]
  | succ _ ih => rw [accum, ih, sum_range_succ]

private def bfast (a b : ℕ → ℕ) (k : ℕ) : ℕ :=
  accum (fun j => Nat.fast_choose k j * a j * b (k-j)) (k+1)

private def ufast (v : ℤ) (k : ℕ) : ℕ :=
  (if 0 ≤ (k:ℤ)+v ∧ ((k:ℤ)+v)%2=0 then Nat.fast_choose k (((k:ℤ)+v).toNat/2) else 0)^2

private def agrees (f g : ℕ → ℕ) (n : ℕ) : Prop := ∀ j < n, f j = g j

private lemma extend {f g : ℕ → ℕ} {m n : ℕ}
    (h : agrees f g m) (a : ∀ i : Fin n, f (m+i) = g (m+i)) : agrees f g (m+n) := by
  intro j hj
  by_cases h₁ : j < m
  · exact h j h₁
  · have he : m + (j-m) = j := by omega
    simpa only [he] using a ⟨j-m, by omega⟩

private lemma swap_bc {a b A B : ℕ → ℕ} {n : ℕ}
    (ha : agrees a A n) (hb : agrees b B n) : agrees (bc a b) (bfast A B) n := by
  intro k hk
  rw [bc, bfast, accum_eq]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [ha j (by omega), hb (k-j) (by omega), Nat.choose_eq_fast_choose]

private lemma real_scaled (f : ℕ → ℕ) (N : ℕ) :
    (∑ j ∈ range (N+1), (f j : ℝ)/16^j) =
      (accum (fun j => f j * 16^(N-j)) (N+1) : ℝ)/16^N := by
  rw [eq_div_iff (by positivity : (16:ℝ)^N ≠ 0), sum_mul, accum_eq]
  push_cast
  apply sum_congr rfl
  intro j hj
  have he : j + (N-j) = N := by have := mem_range.mp hj; omega
  calc
    _ = (f j : ℝ) / 16^j * (16^j * 16^(N-j)) := by rw [←pow_add, he]
    _ = _ := by field_simp

private lemma replace_sum {f g : ℕ → ℕ} {N : ℕ} (h : agrees f g (N+1)) :
    (∑ j ∈ range (N+1), (f j : ℝ)/16^j) = ∑ j ∈ range (N+1), (g j : ℝ)/16^j := by
  apply sum_congr rfl
  intro j hj
  rw [h j (mem_range.mp hj)]

private def s0 (j : ℕ) : ℕ := ([
  1,
  0,
  4,
  0,
  36,
  0,
  400,
  0,
  4900,
  0,
  63504,
  0,
  853776,
  0,
  11778624,
  0,
  165636900,
  0,
  2363904400,
  0,
  34134779536,
  0,
  497634306624,
  0,
  7312459672336,
  0,
  108172480360000,
  0,
  1609341595560000,
  0,
  24061445010950400,
  0,
  361297635242552100,
  0,
  5445717990022688400,
  0,
  82358080713306090000,
  0,
  1249287673091590440000,
  0,
  19001665507723090592400,
  0,
  289721539396666805313600,
  0,
  4427232449127577876238400,
  0,
  67789381546187865401760000,
  0,
  1039907943302284685225610000,
  0,
  15979641419960227387050813504,
  0,
  245935191321399712625557194816,
  0,
  3790573127143000234651249164544,
  0,
  58502467906161100560306268993600,
  0,
  904040514754422904734530644281600,
  0,
  13986511252711760583915116323307776,
  0,
  216623552013904104610814351046943744,
  0,
  3358511241965567934376258434786405156,
  0,
  52120146913882551047712366894297747600,
  0,
  809575569191760455547338460167829027600,
  0,
  12585760930357458053423276437090723266624,
  0,
  195817348302259092738601038640044246873616,
  0,
  3048971947707052462246909963222193693468224,
  0,
  47508219406792714958833430867381826941160000,
  0,
  740765898390201201817024093656033798643360000,
  0,
  11557799929633114251350118421268267343333024400,
  0,
  180441940126883670679614817280050213062719745600,
  0,
  2818740420712248542657293596921237908818767182400,
  0,
  44057110956508373652134010249336817503981812640000,
  0,
  688984034772338595398765131357913991090161859240000,
  0,
  10780133411223099287217024405898344145037376962054400,
  0,
  168752901282303374664355726096869920349819505903161600,
  0,
  2642904197719586939741082254435179612685538988784870400,
  0,
  41410087472950125227714005809509541674456578773929610000,
  0,
  649108726418971642261659443001541487071989920339697960000,
  0,
  10179063404211745705290438721372972983668117134799007529536,
  0,
  159687236887910831125978877964976082132100673421122146572544,
  0,
  2506097479502730780200458456110105407306887639533557474834496,
  0,
  39344570610918628482321188292793039680396491599654640313350400,
  0,
  617909449827719310691488730815072031962770140362751683055622400,
  0,
  9707612791276870254975970394464622560991301867966747433234842624,
  0,
  152560583164951936749437412283416600221905395810227417251130734656,
  0,
  2398333131958474952728305715539484848548488764667028489848800678144,
  0,
  37714572735018824316090182030927095269980694307635495574614017798400,
  0,
  593248820648862609667289286781224943580311088051964721540811593958400,
  0,
  9334440610231714906109426211232140473378650353226524913043814424494336,
  0,
  146912706234240836270194151205213403569725148961665736363208263358260224,
  0,
  2312843218124692624278634041190086974616411840417316259561891588290446336,
  0,
  36420433643938848328902652450083254198419183680040883402020212715584000000,
  0,
  573657396721767270211787970085344538053030286694706453507015635634428062500,
  0,
  9037853480565140017604131228582455344606368758235843874849938170501791610000,
  0,
  142422960128538446136000455476311768750036633847644918949770237781433650890000,
  0,
  2244882817298923211138081583355294165666650047788809063312529058690826331560000,
  0,
  35391859295218750452414824270458681807331052872795021781030140220277084682250000,
  0,
  558092675582407668339738573183985716313208595983608287173412897957891705441000000,
  0,
  8802374355043019232646603242847173897867349618774935278757151511383204604755560000,
  0,
  138861340648768312131915984186506379102162886547006140271351659748311438799559840000,
  0,
  2191030520776746307704899660979837149892074743055346112969807168358966521614351210000,
  0,
  34577907073995940040904871737362414018750888701624058566477910088006958991887209000000,
  0,
  545795466736287997329374268351106212221466730426146297708561840096232561618473849000000,
  0,
  8616679222764323433748933782515846412464912271780177034970866781849926471460791410950400
] : List ℕ).getD j 0

private lemma s0_0 : agrees (ufast 0) s0 0 := by intro i hi; omega

private lemma s0_8 : agrees (ufast 0) s0 8 :=
  extend (m:=0) (n:=8) s0_0 (by decide +kernel)

private lemma s0_16 : agrees (ufast 0) s0 16 :=
  extend (m:=8) (n:=8) s0_8 (by decide +kernel)

private lemma s0_24 : agrees (ufast 0) s0 24 :=
  extend (m:=16) (n:=8) s0_16 (by decide +kernel)

private lemma s0_32 : agrees (ufast 0) s0 32 :=
  extend (m:=24) (n:=8) s0_24 (by decide +kernel)

private lemma s0_40 : agrees (ufast 0) s0 40 :=
  extend (m:=32) (n:=8) s0_32 (by decide +kernel)

private lemma s0_48 : agrees (ufast 0) s0 48 :=
  extend (m:=40) (n:=8) s0_40 (by decide +kernel)

private lemma s0_56 : agrees (ufast 0) s0 56 :=
  extend (m:=48) (n:=8) s0_48 (by decide +kernel)

private lemma s0_64 : agrees (ufast 0) s0 64 :=
  extend (m:=56) (n:=8) s0_56 (by decide +kernel)

private lemma s0_72 : agrees (ufast 0) s0 72 :=
  extend (m:=64) (n:=8) s0_64 (by decide +kernel)

private lemma s0_80 : agrees (ufast 0) s0 80 :=
  extend (m:=72) (n:=8) s0_72 (by decide +kernel)

private lemma s0_88 : agrees (ufast 0) s0 88 :=
  extend (m:=80) (n:=8) s0_80 (by decide +kernel)

private lemma s0_96 : agrees (ufast 0) s0 96 :=
  extend (m:=88) (n:=8) s0_88 (by decide +kernel)

private lemma s0_104 : agrees (ufast 0) s0 104 :=
  extend (m:=96) (n:=8) s0_96 (by decide +kernel)

private lemma s0_112 : agrees (ufast 0) s0 112 :=
  extend (m:=104) (n:=8) s0_104 (by decide +kernel)

private lemma s0_120 : agrees (ufast 0) s0 120 :=
  extend (m:=112) (n:=8) s0_112 (by decide +kernel)

private lemma s0_128 : agrees (ufast 0) s0 128 :=
  extend (m:=120) (n:=8) s0_120 (by decide +kernel)

private lemma s0_136 : agrees (ufast 0) s0 136 :=
  extend (m:=128) (n:=8) s0_128 (by decide +kernel)

private lemma s0_144 : agrees (ufast 0) s0 144 :=
  extend (m:=136) (n:=8) s0_136 (by decide +kernel)

private lemma s0_151 : agrees (ufast 0) s0 151 :=
  extend (m:=144) (n:=7) s0_144 (by decide +kernel)

private def s2 (j : ℕ) : ℕ := ([
  0,
  0,
  1,
  0,
  16,
  0,
  225,
  0,
  3136,
  0,
  44100,
  0,
  627264,
  0,
  9018009,
  0,
  130873600,
  0,
  1914762564,
  0,
  28210561600,
  0,
  418151049316,
  0,
  6230734868736,
  0,
  93271169290000,
  0,
  1401915345465600,
  0,
  21147754404155625,
  0,
  320042195924198400,
  0,
  4857445984927644900,
  0,
  73916947787011560000,
  0,
  1127482124965160372100,
  0,
  17235070755304390560000
] : List ℕ).getD j 0

private lemma s2_0 : agrees (ufast 2) s2 0 := by intro i hi; omega

private lemma s2_8 : agrees (ufast 2) s2 8 :=
  extend (m:=0) (n:=8) s2_0 (by decide +kernel)

private lemma s2_16 : agrees (ufast 2) s2 16 :=
  extend (m:=8) (n:=8) s2_8 (by decide +kernel)

private lemma s2_24 : agrees (ufast 2) s2 24 :=
  extend (m:=16) (n:=8) s2_16 (by decide +kernel)

private lemma s2_32 : agrees (ufast 2) s2 32 :=
  extend (m:=24) (n:=8) s2_24 (by decide +kernel)

private lemma s2_40 : agrees (ufast 2) s2 40 :=
  extend (m:=32) (n:=8) s2_32 (by decide +kernel)

private lemma s2_41 : agrees (ufast 2) s2 41 :=
  extend (m:=40) (n:=1) s2_40 (by decide +kernel)

private def s4 (j : ℕ) : ℕ := ([
  0,
  0,
  0,
  0,
  1,
  0,
  36,
  0,
  784,
  0,
  14400,
  0,
  245025,
  0,
  4008004,
  0,
  64128064,
  0,
  1012766976,
  0,
  15868440900,
  0,
  247426656400,
  0,
  3846525097536,
  0,
  59693548345600,
  0,
  925483177280025,
  0,
  14342421672022500,
  0,
  222251524947360000,
  0,
  3444615435294950400,
  0,
  53404994776115852100,
  0,
  828354214260117824400,
  0,
  12855083765836539240000,
  0,
  199608178340436596640000,
  0,
  3101259592494968009004900,
  0,
  48212561370999323072236176,
  0,
  749974224747880124797595904,
  0,
  11673344597823235727263360000,
  0,
  181804152902514239845430410000,
  0,
  2833133537802086752343350653504,
  0,
  44175276122626094292291192701184,
  0,
  689182205064447006242668947997696,
  0,
  10757827099840591248094993359285225,
  0,
  168013327645081550660989630162152100,
  0,
  2625333237068391244764440870143435776,
  0,
  41043042263229526477750002096631320576,
  0,
  641951203606953999320518789424236128484,
  0,
  10045347179093054963439059421225376963600,
  0,
  157261210421434320111432111184202557185600,
  0,
  2463006006831686694575828330696169319098624,
  0,
  38591370159124952115532726882869666848724100,
  0,
  604908507218902537321376273600161651089968400,
  0,
  9485452964625023047399725689005995852921760000,
  0,
  148795464044812578920484079939154170806764160000,
  0,
  2334958216662597162070236252970389408395243024400,
  0,
  36653978969427136467006367884299035837265897217600,
  0,
  575586675499845659352499518116454486452839777286400,
  0,
  9041555174560643057060269528266788893819948775040000,
  0,
  142073718842845738805914301569431461277991078331002500,
  0,
  2233151386713434097114323618287683895728795095701904400,
  0,
  35111725273923979766923553564632728812269394103581942784,
  0,
  552219478679279493074024285948173680661205586818432372736,
  0,
  8687462617328138983300383219847349098558456280702097210000,
  0,
  136707436823897639270839826704429677387347598500072510760000,
  0,
  2151819012018562452008677424941412447613723071827476596449536,
  0,
  33878980884011204719257212896721204575709966808247957472265216,
  0,
  533534690879010087443461652429837543955183903440448958190953104,
  0,
  8404261914829184571716487456553840462317307861518995879601614400,
  0,
  132415271298696503047298470679664284917181445641386535746581734400,
  0,
  2086773255274595377860238738343337054791506997620201406513805594624,
  0,
  32893369712509192993936499151885943841026741661857064326194744089664,
  0,
  518602639874221062413267759600781877050725879185695545871742452254976,
  0,
  8178087858011756999002545492193161038929420104199043508459863795942400,
  0,
  128990299668384489834000494721484629503693308719507081155423877705830400,
  0,
  2034924010611276451581324152279002454785896702452629284070303754150237961,
  0,
  32108715280282532994114149662301127707308209172768365809896475943439102500,
  0,
  506732851173558708888102222471554066941443843682805651328695092771944960000,
  0,
  7998609251820135736792889576896393572392343982082015182127840404257024000000,
  0,
  126277844906042645600605304249660908096981645878094254084160089963918098062500,
  0,
  1993954047575301740685010948956233568381598497863370252206623282618568441610000,
  0,
  31490281868571589440172319989284177164611124463810851228810824370260123899240000,
  0,
  497404319370663644282453290535951828580248842925159920140384737575912765203360000,
  0,
  7858006900949371457156614464786032127065685320244312517931576500699956418475062500,
  0,
  124160490107093712177720046184532869138344148121105920631861413015735369574152250000,
  0,
  1962099187198251236050486786337744746052658327972051390061096590120820651963270560000,
  0,
  31011548305407986541802094205206977145423499743810037769477928685691077473611031577600,
  0,
  490218134050277893752504077156408570236589794597431594515154171351172068484330653920400,
  0,
  7750277573609914708867125622846585072479046260583715445785578446051018543332102649000000
] : List ℕ).getD j 0

private lemma s4_0 : agrees (ufast 4) s4 0 := by intro i hi; omega

private lemma s4_8 : agrees (ufast 4) s4 8 :=
  extend (m:=0) (n:=8) s4_0 (by decide +kernel)

private lemma s4_16 : agrees (ufast 4) s4 16 :=
  extend (m:=8) (n:=8) s4_8 (by decide +kernel)

private lemma s4_24 : agrees (ufast 4) s4 24 :=
  extend (m:=16) (n:=8) s4_16 (by decide +kernel)

private lemma s4_32 : agrees (ufast 4) s4 32 :=
  extend (m:=24) (n:=8) s4_24 (by decide +kernel)

private lemma s4_40 : agrees (ufast 4) s4 40 :=
  extend (m:=32) (n:=8) s4_32 (by decide +kernel)

private lemma s4_48 : agrees (ufast 4) s4 48 :=
  extend (m:=40) (n:=8) s4_40 (by decide +kernel)

private lemma s4_56 : agrees (ufast 4) s4 56 :=
  extend (m:=48) (n:=8) s4_48 (by decide +kernel)

private lemma s4_64 : agrees (ufast 4) s4 64 :=
  extend (m:=56) (n:=8) s4_56 (by decide +kernel)

private lemma s4_72 : agrees (ufast 4) s4 72 :=
  extend (m:=64) (n:=8) s4_64 (by decide +kernel)

private lemma s4_80 : agrees (ufast 4) s4 80 :=
  extend (m:=72) (n:=8) s4_72 (by decide +kernel)

private lemma s4_88 : agrees (ufast 4) s4 88 :=
  extend (m:=80) (n:=8) s4_80 (by decide +kernel)

private lemma s4_96 : agrees (ufast 4) s4 96 :=
  extend (m:=88) (n:=8) s4_88 (by decide +kernel)

private lemma s4_104 : agrees (ufast 4) s4 104 :=
  extend (m:=96) (n:=8) s4_96 (by decide +kernel)

private lemma s4_112 : agrees (ufast 4) s4 112 :=
  extend (m:=104) (n:=8) s4_104 (by decide +kernel)

private lemma s4_120 : agrees (ufast 4) s4 120 :=
  extend (m:=112) (n:=8) s4_112 (by decide +kernel)

private lemma s4_128 : agrees (ufast 4) s4 128 :=
  extend (m:=120) (n:=8) s4_120 (by decide +kernel)

private lemma s4_136 : agrees (ufast 4) s4 136 :=
  extend (m:=128) (n:=8) s4_128 (by decide +kernel)

private lemma s4_144 : agrees (ufast 4) s4 144 :=
  extend (m:=136) (n:=8) s4_136 (by decide +kernel)

private lemma s4_151 : agrees (ufast 4) s4 151 :=
  extend (m:=144) (n:=7) s4_144 (by decide +kernel)

private def p0 (j : ℕ) : ℕ := ([
  1,
  0,
  8,
  0,
  168,
  0,
  5120,
  0,
  190120,
  0,
  7939008,
  0,
  357713664,
  0,
  16993726464,
  0,
  839358285480,
  0,
  42714450658880,
  0,
  2225741588095168,
  0,
  118227198981126144,
  0,
  6380762273973278464,
  0,
  349019710593278412800,
  0,
  19310744204362333900800,
  0,
  1079054103459778710405120,
  0,
  60818479243449308702049960,
  0,
  3454039994708417142139594560,
  0,
  197490435307460298840440788800,
  0,
  11360014502638218575756079820800,
  0,
  656992880831611307070049327485120,
  0,
  38182526849044031197596083174760960,
  0,
  2228925191153772054359769866962575360,
  0,
  130642221205751821180454091455388057600,
  0,
  7685652105392951743099919578297662969600,
  0,
  453687526340726999466185734291092880939008,
  0,
  26865624278707814098320171698639130024536064,
  0,
  1595507883441056800836236333149791985348050944,
  0,
  95010559630095112452701218196957817465284546560,
  0,
  5671973497969435568980604951629770694726804930560,
  0,
  339400613020464943321820563716624850094846472945664,
  0,
  20353590735349545626273596834297878264431310890074112,
  0,
  1223093236659569612117465703994253638159195729207494312,
  0,
  73640006522839054333566645432098046184535441338869176640,
  0,
  4441751428524916244970239409605289784727778636714056523840,
  0,
  268371006025652006564567240516462529836748525193696970686464,
  0,
  16241135215851907274937886413534055087730347896316862389602112,
  0,
  984370374072341772945167553656530923040003787862740301575286272,
  0,
  59748499018024410788813503432369278391424468228225775011295283200,
  0,
  3631528359864014922416588015942340473486412187214078122110960435200,
  0,
  221012053991085327542689805253246252800998397549518639404243893260480,
  0,
  13467248319850446115015892105093236675336602927723342449351562182499840,
  0,
  821584920021912626050659443358728038486609904804251606063464223317834240,
  0,
  50177940954225299428458290264334511378199399542895147597840022431906611200,
  0,
  3067875559225924902267742372488148451563575039425262568980562144951691059200,
  0,
  187761438282860091511291436853760505164688143452537396058935294110249481338880,
  0,
  11502690209271587443923651374450573647039194320033689071184422462098793259991040,
  0,
  705340207968385417220333866606620197533159953859548463644536718744249870204272640,
  0,
  43289945609188781567656949912522563155569822788377075780700738306500941198052038400,
  0,
  2659185595672363172567728851071593294639595805327593685189183430284212866999349606400,
  0,
  163481443380087416632279448361484485900921794816941809380834609069208470347747273095168,
  0,
  10058480133856085986544009712400124997672799860397203916648786115478034639203335959609344,
  0,
  619337028813001246855382825026758173015335073755937350967070351059055526210017784257767424,
  0,
  38162777128255577019987992735132508242404411503886216817948172590117398383886429780122255360,
  0,
  2353202457082606138674949672737832381508131939855687223349658306703945435882291076040983183360,
  0,
  145202407866784758583896590776280351155290185711546533926204917832716185287754391037387309318144,
  0,
  8965467784702907735482451211318968537903814044608602183245158543470338484990923537933858309885952,
  0,
  553919519691359958425720996804698218599594438710876848471180332218245114766270841275847302128893952,
  0,
  34244076091500718485292340618498753986328086170033201126684397487550005138772316921113424214722314240,
  0,
  2118264953034119530552695708761331043731536779719979108491887371124010426877703382868412504122919485440,
  0,
  131106003861125013113980330575866309151227916367001562773183115023573393177754069559102801252710498238464,
  0,
  8119031067880713988040167545972038943699422674642294953479665293745481179614070571854759716298193527898112,
  0,
  503057232902123396422735869317124927575042146358722252197090286103871510880346161422291589199545853329539072,
  0,
  31185648648068704012879285750850525286749807499100331740818115815914018741449341658957264776057618192924672000,
  0,
  1934235371582150401230854075795270143478961741021737183257163192272593495904728106724835412041180711603145017000,
  0,
  120025716596272600551462369539110649709750635558362580014906478627852581425713829159591248978584978506383979412800,
  0,
  7451493707434653502973872872962187783967570806917757325747772511371088404275363810467503601133561946077545526862400,
  0,
  462818063811453073768116496132007436395875616849054750863456898600428379187855446621657812058740970171228985557606400,
  0,
  28758706611545827230457854937853974391386279665517969851859211036086866455792414939737102901709703207142425370394792000,
  0,
  1787783389475219487584551893597200520050397972363861093157993424295132417658350109732941100928141202348210257696398272000,
  0,
  111183821165321695830619212445592966754563311623653945022618525914854807597945213559155987479726953975941433738088138700800,
  0,
  6917422826449169046547601993093885313055191834050840069487316269758544943043206965539967640303869066137351542785375164006400,
  0,
  430544624560409828598101373210727146887756977706744771507012034695805357490572410262449780399200157426884433019562179002222400,
  0,
  26807631004360018054091085767474413904318853318953331830725719539047663719232024970126667753230893981714816474533419815312704000,
  0,
  1669785195435102575122542670348518633031049442234322552419758401478609766763880351046019716122830317207327563029679662504872384000,
  0,
  104044792109992213578976281593335467065555201695329167943843137172529948939752502034183506759301862464525577941908897085141910405120
] : List ℕ).getD j 0

private lemma p0_0 : agrees (bfast s0 s0) p0 0 := by intro i hi; omega

private lemma p0_8 : agrees (bfast s0 s0) p0 8 :=
  extend (m:=0) (n:=8) p0_0 (by decide +kernel)

private lemma p0_16 : agrees (bfast s0 s0) p0 16 :=
  extend (m:=8) (n:=8) p0_8 (by decide +kernel)

private lemma p0_24 : agrees (bfast s0 s0) p0 24 :=
  extend (m:=16) (n:=8) p0_16 (by decide +kernel)

private lemma p0_32 : agrees (bfast s0 s0) p0 32 :=
  extend (m:=24) (n:=8) p0_24 (by decide +kernel)

private lemma p0_40 : agrees (bfast s0 s0) p0 40 :=
  extend (m:=32) (n:=8) p0_32 (by decide +kernel)

private lemma p0_48 : agrees (bfast s0 s0) p0 48 :=
  extend (m:=40) (n:=8) p0_40 (by decide +kernel)

private lemma p0_56 : agrees (bfast s0 s0) p0 56 :=
  extend (m:=48) (n:=8) p0_48 (by decide +kernel)

private lemma p0_64 : agrees (bfast s0 s0) p0 64 :=
  extend (m:=56) (n:=8) p0_56 (by decide +kernel)

private lemma p0_72 : agrees (bfast s0 s0) p0 72 :=
  extend (m:=64) (n:=8) p0_64 (by decide +kernel)

private lemma p0_80 : agrees (bfast s0 s0) p0 80 :=
  extend (m:=72) (n:=8) p0_72 (by decide +kernel)

private lemma p0_88 : agrees (bfast s0 s0) p0 88 :=
  extend (m:=80) (n:=8) p0_80 (by decide +kernel)

private lemma p0_96 : agrees (bfast s0 s0) p0 96 :=
  extend (m:=88) (n:=8) p0_88 (by decide +kernel)

private lemma p0_104 : agrees (bfast s0 s0) p0 104 :=
  extend (m:=96) (n:=8) p0_96 (by decide +kernel)

private lemma p0_112 : agrees (bfast s0 s0) p0 112 :=
  extend (m:=104) (n:=8) p0_104 (by decide +kernel)

private lemma p0_120 : agrees (bfast s0 s0) p0 120 :=
  extend (m:=112) (n:=8) p0_112 (by decide +kernel)

private lemma p0_128 : agrees (bfast s0 s0) p0 128 :=
  extend (m:=120) (n:=8) p0_120 (by decide +kernel)

private lemma p0_136 : agrees (bfast s0 s0) p0 136 :=
  extend (m:=128) (n:=8) p0_128 (by decide +kernel)

private lemma p0_144 : agrees (bfast s0 s0) p0 144 :=
  extend (m:=136) (n:=8) p0_136 (by decide +kernel)

private lemma p0_151 : agrees (bfast s0 s0) p0 151 :=
  extend (m:=144) (n:=7) p0_144 (by decide +kernel)

private def p2 (j : ℕ) : ℕ := ([
  0,
  0,
  1,
  0,
  40,
  0,
  1725,
  0,
  79856,
  0,
  3874080,
  0,
  194312448,
  0,
  9999074085,
  0,
  525281442400,
  0,
  28071413895096,
  0,
  1522008260826560,
  0,
  83549143144314848,
  0,
  4635663721006886400,
  0,
  259618117054563904000,
  0,
  14659648930828804976640,
  0,
  833818300058773433380725,
  0,
  47734994415008334678793920,
  0,
  2748717011467487503423734600,
  0,
  159112007933682533381805384000,
  0,
  9254268089716387463352075566040,
  0,
  540582737999159992443232000732800
] : List ℕ).getD j 0

private lemma p2_0 : agrees (bfast s2 s0) p2 0 := by intro i hi; omega

private lemma p2_8 : agrees (bfast s2 s0) p2 8 :=
  extend (m:=0) (n:=8) p2_0 (by decide +kernel)

private lemma p2_16 : agrees (bfast s2 s0) p2 16 :=
  extend (m:=8) (n:=8) p2_8 (by decide +kernel)

private lemma p2_24 : agrees (bfast s2 s0) p2 24 :=
  extend (m:=16) (n:=8) p2_16 (by decide +kernel)

private lemma p2_32 : agrees (bfast s2 s0) p2 32 :=
  extend (m:=24) (n:=8) p2_24 (by decide +kernel)

private lemma p2_40 : agrees (bfast s2 s0) p2 40 :=
  extend (m:=32) (n:=8) p2_32 (by decide +kernel)

private lemma p2_41 : agrees (bfast s2 s0) p2 41 :=
  extend (m:=40) (n:=1) p2_40 (by decide +kernel)

private def p4 (j : ℕ) : ℕ := ([
  0,
  0,
  0,
  0,
  1,
  0,
  96,
  0,
  7336,
  0,
  511680,
  0,
  33748605,
  0,
  2147153008,
  0,
  133470793456,
  0,
  8174012985216,
  0,
  495862086089760,
  0,
  29902624775260160,
  0,
  1796842988765223168,
  0,
  107759756524363274240,
  0,
  6456834145116310848165,
  0,
  386830614140082207219600,
  0,
  23183561381383206744981600,
  0,
  1390424290000329698618085120,
  0,
  83468623776999539125467059640,
  0,
  5016193227870740250921724343040,
  0,
  301816048713755796127941704548800,
  0,
  18182435193711288127072535220748800,
  0,
  1096770048565218051579342703260465120,
  0,
  66242427442977462671500476887642558976,
  0,
  4006000795003233271259390524259660975616,
  0,
  242567455706879454396273676104890784870400,
  0,
  14705853456669875344077246354406056482982400,
  0,
  892630110032442380168528533350820516206379008,
  0,
  54245343348912092496186374399091239644191879168,
  0,
  3300260566074127445229329120811662936844158271488,
  0,
  201008121705421204095623732057828175390529820763765,
  0,
  12255843578577560220181212738508950520507919698969040,
  0,
  748034664585640180697120781251779530075939119391017664,
  0,
  45701877429083480571284933881969002268973768500927077888,
  0,
  2794894189966882792158740377635071692844120239093376765768,
  0,
  171080816133295763768077522766977089094553248075578485415680,
  0,
  10481607895151640879308799187011257716728059464990093211714880,
  0,
  642734584939714387719720040625510970176971892545449647167870464,
  0,
  39445693227488362663105746397206937980822780105738050407004095960,
  0,
  2422808964389454782865819062304545295098281152975980685487461932160,
  0,
  148928697876143209597269168509677762814461846768908396227537272182400,
  0,
  9161481874265211714748669239891321989192571578193827287439070973670400,
  0,
  563988337477027360178199982786281376749269230860278734632134987949780480,
  0,
  34744094224607017977612697644908110931371286627232846963636016108292751360,
  0,
  2141845785834389382990306134921324065748100403526344341193112836197730344960,
  0,
  132124095251985807088675300227177400300116950130300979878349400915234738995200,
  0,
  8155548679278748534064480134740068292660050215499951069846662738033808792575200,
  0,
  503724152161967700989934822270030604855040995985335335146541268127730162649658880,
  0,
  31130943253087992923701052515150051993341128641573172371598162135022002295480093696,
  0,
  1925056788310126404887202922676016587876968486533927014696218541505163993907249012736,
  0,
  119107405167097659263295555955122965002939002656443241691185859171898510553565565036800,
  0,
  7373445164606657037189045062669879116910795775197612832520251205757004161250438701260800,
  0,
  456700466838704909233290620141809051555961246675859469519292094359784921756720243997575168,
  0,
  28301854916706325122974916299326850842604939647168855287649708986437527837665583622818480128,
  0,
  1754745787315781320140416093222862657235614165570390880554940172974075885698700151542489717248,
  0,
  108848655757369754288462071172605780319603344743710347570348683977342174544515830884112300400640,
  0,
  6755156774355843280846847165415058722673686770510725390464881414901543400539914903186567182295040,
  0,
  419416477843395504170519673040607560380230576511673898672927670188620671164706845270513185661190144,
  0,
  26052395600810374596913924533974783392201903419768026315745893715625964192501854323606552422015705088,
  0,
  1618961817093254788106589725914032913536212004534219719891354797950909481263334535825754001696573882368,
  0,
  100648468914283021163427887448164944986255956939354347802731761996318133401086528840038268293080609914880,
  0,
  6259713015533000742318263245141715111026798819339184009768547753966285748080627017592887661234535417774080,
  0,
  389469637805482495960215539304749771890307199331223887313088179974334689587367618565531051130348511181165589,
  0,
  24241537213185338942940721875446836916568109663027206426019012484929521676833743045691554898809645438156715600,
  0,
  1509418525863848034777908267066256659547441741961359145899685051691584643245012826151869605663774005546163977600,
  0,
  94019499921176148126568771518061642696486158547027643731356339698515182258769623228169651048954396126889426304000,
  0,
  5858424888851722114426516614633749890097915152648957485870524678583650135114138228214127661500061043420643107009000,
  0,
  365169537381187075361870995057659218725570105837262004118883391607782038766459944228154536979300451691183138989612800,
  0,
  22769588541035499221972525648166760146604158985277114468294969197825853931454805691901832985708187292189754069688257600,
  0,
  1420231521189046045805299863754624242114216564432191354200384411787945938584658298787055156766528024387782789928510553600,
  0,
  88614118593302897746585587700045338605312862701111183659937452803868665339148582841619809949163069672515465968734171497000,
  0,
  5530738415932734115933637930735465368870616164677142060821363150471127325563970976692862839231049130353260588027883095472000,
  0,
  345299910837512857609735404577596291223564716992524254373238330236218598761981018839578220564925883549457216630707487467900800,
  0,
  21564520658427227947797540101396895092823896022597022199848647757982046514333384004825138839560548573399456412764408161561328640,
  0,
  1347131832358314612579209049141945707778522912767141563848264438170367353177781580322942621494324333304847724621937677556862954240,
  0,
  84179121721744146808388873158933120220966784272618491511453385603411249201877179934983002072179516467527637373938498545381664768000
] : List ℕ).getD j 0

private lemma p4_0 : agrees (bfast s4 s0) p4 0 := by intro i hi; omega

private lemma p4_8 : agrees (bfast s4 s0) p4 8 :=
  extend (m:=0) (n:=8) p4_0 (by decide +kernel)

private lemma p4_16 : agrees (bfast s4 s0) p4 16 :=
  extend (m:=8) (n:=8) p4_8 (by decide +kernel)

private lemma p4_24 : agrees (bfast s4 s0) p4 24 :=
  extend (m:=16) (n:=8) p4_16 (by decide +kernel)

private lemma p4_32 : agrees (bfast s4 s0) p4 32 :=
  extend (m:=24) (n:=8) p4_24 (by decide +kernel)

private lemma p4_40 : agrees (bfast s4 s0) p4 40 :=
  extend (m:=32) (n:=8) p4_32 (by decide +kernel)

private lemma p4_48 : agrees (bfast s4 s0) p4 48 :=
  extend (m:=40) (n:=8) p4_40 (by decide +kernel)

private lemma p4_56 : agrees (bfast s4 s0) p4 56 :=
  extend (m:=48) (n:=8) p4_48 (by decide +kernel)

private lemma p4_64 : agrees (bfast s4 s0) p4 64 :=
  extend (m:=56) (n:=8) p4_56 (by decide +kernel)

private lemma p4_72 : agrees (bfast s4 s0) p4 72 :=
  extend (m:=64) (n:=8) p4_64 (by decide +kernel)

private lemma p4_80 : agrees (bfast s4 s0) p4 80 :=
  extend (m:=72) (n:=8) p4_72 (by decide +kernel)

private lemma p4_88 : agrees (bfast s4 s0) p4 88 :=
  extend (m:=80) (n:=8) p4_80 (by decide +kernel)

private lemma p4_96 : agrees (bfast s4 s0) p4 96 :=
  extend (m:=88) (n:=8) p4_88 (by decide +kernel)

private lemma p4_104 : agrees (bfast s4 s0) p4 104 :=
  extend (m:=96) (n:=8) p4_96 (by decide +kernel)

private lemma p4_112 : agrees (bfast s4 s0) p4 112 :=
  extend (m:=104) (n:=8) p4_104 (by decide +kernel)

private lemma p4_120 : agrees (bfast s4 s0) p4 120 :=
  extend (m:=112) (n:=8) p4_112 (by decide +kernel)

private lemma p4_128 : agrees (bfast s4 s0) p4 128 :=
  extend (m:=120) (n:=8) p4_120 (by decide +kernel)

private lemma p4_136 : agrees (bfast s4 s0) p4 136 :=
  extend (m:=128) (n:=8) p4_128 (by decide +kernel)

private lemma p4_144 : agrees (bfast s4 s0) p4 144 :=
  extend (m:=136) (n:=8) p4_136 (by decide +kernel)

private lemma p4_151 : agrees (bfast s4 s0) p4 151 :=
  extend (m:=144) (n:=7) p4_144 (by decide +kernel)

private def w2 (j : ℕ) : ℕ := ([
  0,
  0,
  1,
  0,
  88,
  0,
  9045,
  0,
  1080016,
  0,
  145043640,
  0,
  21329770176,
  0,
  3366054264573,
  0,
  561522242812960,
  0,
  97914875420007360,
  0,
  17697574546463219200,
  0,
  3294616255829017439320,
  0,
  628663304747518393772160,
  0,
  122497464989349585990712000,
  0,
  24302760187027488349552104960,
  0,
  4897636983736106741940649733325,
  0,
  1000684233188966423415039447159360,
  0,
  206971801754632571080133754415026480,
  0,
  43277930349587734669020363339039542400,
  0,
  9138797999335318161262459851440483129280,
  0,
  1947042107526753979466715606750419088460800
] : List ℕ).getD j 0

private lemma w2_0 : agrees (bfast p2 p0) w2 0 := by intro i hi; omega

private lemma w2_8 : agrees (bfast p2 p0) w2 8 :=
  extend (m:=0) (n:=8) w2_0 (by decide +kernel)

private lemma w2_16 : agrees (bfast p2 p0) w2 16 :=
  extend (m:=8) (n:=8) w2_8 (by decide +kernel)

private lemma w2_24 : agrees (bfast p2 p0) w2 24 :=
  extend (m:=16) (n:=8) w2_16 (by decide +kernel)

private lemma w2_32 : agrees (bfast p2 p0) w2 32 :=
  extend (m:=24) (n:=8) w2_24 (by decide +kernel)

private lemma w2_40 : agrees (bfast p2 p0) w2 40 :=
  extend (m:=32) (n:=8) w2_32 (by decide +kernel)

private lemma w2_41 : agrees (bfast p2 p0) w2 41 :=
  extend (m:=40) (n:=1) w2_40 (by decide +kernel)

private lemma cv2 : agrees (fun k => c k 2) w2 41 := by
  have hs2 : agrees (u 2) s2 41 := by
    intro j hj
    simpa only [u, signCount, Nat.choose_eq_fast_choose, ufast] using s2_41 j hj
  have hs0 : agrees (u 0) s0 41 := by
    intro j hj
    have h := s0_151 j (by omega)
    simpa only [u, signCount, Nat.choose_eq_fast_choose, ufast] using h
  have hp2 : agrees (bc (u 2) (u 0)) p2 41 :=
    fun j hj => (swap_bc hs2 hs0 j hj).trans (p2_41 j hj)
  have hp0 : agrees (bc (u 0) (u 0)) p0 41 :=
    fun j hj => (swap_bc hs0 hs0 j hj).trans (p0_151 j (by omega))
  exact fun j hj => (swap_bc hp2 hp0 j hj).trans (w2_41 j hj)

private def w4 (j : ℕ) : ℕ := ([
  0,
  0,
  0,
  0,
  1,
  0,
  216,
  0,
  40600,
  0,
  7614720,
  0,
  1462251285,
  0,
  288314242216,
  0,
  58197427047760,
  0,
  11977870460924160,
  0,
  2504314956943683000,
  0,
  530319293808415988800,
  0,
  113484548647337921507520,
  0,
  24499074352351217616424960,
  0,
  5328793564647926967061465725,
  0,
  1166714678170291634345246934600,
  0,
  256947848530100585021696955328800,
  0,
  56888808875594548227449042550658560,
  0,
  12656569097771221825847628388833785280,
  0,
  2828479944222082255922369299507479206400,
  0,
  634752151833770525233904521959206996774400,
  0,
  143005934125614048908001684830969078819635200,
  0,
  32337159391002901477078650953560871147120302680,
  0,
  7337665145350479290625428600821038635216568413376,
  0,
  1670480181357551040391277666515403498808252223040640,
  0,
  381486085490770498685556938940541272267505763966617600,
  0,
  87378113563080766807658994969407066485036779386609156800,
  0,
  20070172868107749177425122464848797035400003369568967215616,
  0,
  4622389197854884246341240798473705024487382621489371225662976,
  0,
  1067321700130944849677033730773498677402225470156020218313113600,
  0,
  247051604325305612211085635160170352606395279049950495573134109645,
  0,
  57318766532169890397129509544155643831854513457751592669956894727560,
  0,
  13328431778503149762744016281568689185257812484791007638899364862118976,
  0,
  3105941328796303184127973724000316874223919723308194295268986053277629440,
  0,
  725271795963531212482829152522165978256274525627161491183987674393969632560,
  0,
  169693538552977201329461149754654369303376450501348137272270830612859873667200,
  0,
  39778876280342314486417970767915979197695711133095570617863781229860264741558400,
  0,
  9341788805841638323095125899284054100176242199495876600477325337271687615545241600,
  0,
  2197694596551964262022897468027281934048977583980353953116539959078528952690407839680,
  0,
  517887575853007943083987646157584456405897384033884640231985791873482575850705130380800,
  0,
  122238255729360650611146671780340528858748921029290974829299824021733126282329955176524800,
  0,
  28897241151830694906761505655317935570999461794944954680009266124711048387733776881516134400,
  0,
  6841615140022490536602809816091213851114670903549272049422990268326486178629648937840134868480,
  0,
  1622148504835970411182231582196115398672516260652337755483390029704070413562568140962576867594240,
  0,
  385150231171422124932776662495430918603913396495321492087629082821057645899981319236484652024115200,
  0,
  91570644123037443774289320874540984290125546759087625901350350721553419693601085864113661129175859200,
  0,
  21799620558202178423851683172570194816720068064264770342730993818651447728295878207175951794068771048600,
  0,
  5196239176349361239232937747552800712197920804835819901092186348428815081695527288187280811106367241557440,
  0,
  1240105827893884901178888735075136356212744858370947514887158899087280685106459999659682813981395135894488320,
  0,
  296306050499978221613936535782605708297759536647585762613460192136222159959834787891115878099212515623732736000,
  0,
  70879066490791288528487991874141716997426484052634009378792538917572298621572229558069030774194943889513661024000,
  0,
  16973658297027277237232513376188093943513858220461758694220681911381049520778263068608981144101589001274424928512000,
  0,
  4069095927816476997539600900269803418030278238848226608922696377050130619502494725542244613718382225724954767554488320,
  0,
  976497399675590651040618637412872416376952318049984606473784325998531834505851238293402462958017769311083387230797496320,
  0,
  234574747933856288002601347943507505382087238067870623072364871991397347108921987196882892747544507643505407661383240024000,
  0,
  56404706300144412309265780772870728072810408115499760270946417795500543354914835408859527297432613720053305602039736549158400,
  0,
  13575655828225694751276375463874649388706911875758603476050969865347798695904308506925818870763229157497446543389143808322995200,
  0,
  3270436331200252693876727471508897660231054835731836412364383061578761578031990754782956416703724885957047555716469458682136248320,
  0,
  788566810601324530124872845592005175711752901528882358497461694227520128119645470056514567684054739883566238775136105751120711820800,
  0,
  190304122711520983685509148554446709930872775401141168303639047869625988247518923142206210705074010624816378845984763351041566053683200,
  0,
  45964680765488440050267231082845699708044613744473806620978411442543119913470861007140750721912934818309604029682528336030330658184704000,
  0,
  11111086241347798842717577034148726209859825098488485491848559555001687228082072344308586283405032486101378020378324642179762515313819648000,
  0,
  2688037254164452755142609583154111404321762111993161429687409668606837062679604005453773854633006644692844842631326327847059181524923777494125,
  0,
  650805483359065213705340855674819603934564541443270734497041929510622625321165220507158935469678779753904268172052241702258648104679214767701000,
  0,
  157686787000441592284811756352242108620610181682689349696509440806215495265299826993785447715924375246605522636888621084908189391889246670183760000,
  0,
  38234811905977655369153164460394728214465082833812486573490655420446135874854970661733077139650419480440592980125578167726100679243279436725256960000,
  0,
  9277562037884370554744504921271600404142319114621285828995105634064215239419643494909246270593370112145710851058497644762447855521377992005574655130000,
  0,
  2252745063398188050789224809278030522465714829660227565052998005215544406082926675856408211369475735070378767914926890985079437853290925021081414909936000,
  0,
  547376073733289792765962237789812752482656615894461916787125324206285433690801409979860673893111034268708950354903986828023394726984695454893730119266928000,
  0,
  133090713874711366183659544244990063466829540637398179965880572212960149448559377030596399184254674942375919143287477436383707079752305373386897733865597440000,
  0,
  32381036577250359202078220010847674916262155383256048428243958310074005762222982097551203524571902309363796787126035194385371152534045256186746540946536364790000,
  0,
  7883297436638502139256227317992749847208776795559941888817969207897067977644268389875648388705975713241929477276307009276883474956927610451043736694322757286320000,
  0,
  1920404086058594667990375011044597379937889633350653391189439918227274133464334942975667898940052033304354515839118962059990509038426716221255472339617620063503968000,
  0,
  468099823103599655524674309050501073681004222087924282795387088511121125967532560990385972979452030018423740051031406697012970491348832095396910448579364412711312732160,
  0,
  114166663018560096868939422848044273098961976283541586214705015101918932864754102465432703403109486802761456780512593914125613163211576923798516946529801688300301022582400,
  0,
  27860515812004297131519105901602837276020721459864466077747002118933331448350801274496055488813951303966016994334789975312665812841789710263861405299068086699693000344448000
] : List ℕ).getD j 0

private lemma w4_0 : agrees (bfast p4 p0) w4 0 := by intro i hi; omega

private lemma w4_8 : agrees (bfast p4 p0) w4 8 :=
  extend (m:=0) (n:=8) w4_0 (by decide +kernel)

private lemma w4_16 : agrees (bfast p4 p0) w4 16 :=
  extend (m:=8) (n:=8) w4_8 (by decide +kernel)

private lemma w4_24 : agrees (bfast p4 p0) w4 24 :=
  extend (m:=16) (n:=8) w4_16 (by decide +kernel)

private lemma w4_32 : agrees (bfast p4 p0) w4 32 :=
  extend (m:=24) (n:=8) w4_24 (by decide +kernel)

private lemma w4_40 : agrees (bfast p4 p0) w4 40 :=
  extend (m:=32) (n:=8) w4_32 (by decide +kernel)

private lemma w4_48 : agrees (bfast p4 p0) w4 48 :=
  extend (m:=40) (n:=8) w4_40 (by decide +kernel)

private lemma w4_56 : agrees (bfast p4 p0) w4 56 :=
  extend (m:=48) (n:=8) w4_48 (by decide +kernel)

private lemma w4_64 : agrees (bfast p4 p0) w4 64 :=
  extend (m:=56) (n:=8) w4_56 (by decide +kernel)

private lemma w4_72 : agrees (bfast p4 p0) w4 72 :=
  extend (m:=64) (n:=8) w4_64 (by decide +kernel)

private lemma w4_80 : agrees (bfast p4 p0) w4 80 :=
  extend (m:=72) (n:=8) w4_72 (by decide +kernel)

private lemma w4_88 : agrees (bfast p4 p0) w4 88 :=
  extend (m:=80) (n:=8) w4_80 (by decide +kernel)

private lemma w4_96 : agrees (bfast p4 p0) w4 96 :=
  extend (m:=88) (n:=8) w4_88 (by decide +kernel)

private lemma w4_104 : agrees (bfast p4 p0) w4 104 :=
  extend (m:=96) (n:=8) w4_96 (by decide +kernel)

private lemma w4_112 : agrees (bfast p4 p0) w4 112 :=
  extend (m:=104) (n:=8) w4_104 (by decide +kernel)

private lemma w4_120 : agrees (bfast p4 p0) w4 120 :=
  extend (m:=112) (n:=8) w4_112 (by decide +kernel)

private lemma w4_128 : agrees (bfast p4 p0) w4 128 :=
  extend (m:=120) (n:=8) w4_120 (by decide +kernel)

private lemma w4_136 : agrees (bfast p4 p0) w4 136 :=
  extend (m:=128) (n:=8) w4_128 (by decide +kernel)

private lemma w4_144 : agrees (bfast p4 p0) w4 144 :=
  extend (m:=136) (n:=8) w4_136 (by decide +kernel)

private lemma w4_151 : agrees (bfast p4 p0) w4 151 :=
  extend (m:=144) (n:=7) w4_144 (by decide +kernel)

private lemma cv4 : agrees (fun k => c k 4) w4 151 := by
  have hs4 : agrees (u 4) s4 151 := by
    intro j hj
    simpa only [u, signCount, Nat.choose_eq_fast_choose, ufast] using s4_151 j hj
  have hs0 : agrees (u 0) s0 151 := by
    intro j hj
    have h := s0_151 j (by omega)
    simpa only [u, signCount, Nat.choose_eq_fast_choose, ufast] using h
  have hp4 : agrees (bc (u 4) (u 0)) p4 151 :=
    fun j hj => (swap_bc hs4 hs0 j hj).trans (p4_151 j hj)
  have hp0 : agrees (bc (u 0) (u 0)) p0 151 :=
    fun j hj => (swap_bc hs0 hs0 j hj).trans (p0_151 j (by omega))
  exact fun j hj => (swap_bc hp4 hp0 j hj).trans (w4_151 j hj)

theorem lower_two : (64/10000 : ℝ) < ∑ k ∈ range 41, (c k 2 : ℝ)/16^k := by
  rw [replace_sum (N:=40) cv2, real_scaled, div_lt_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast (show 64*16^40 < accum (fun j => w2 j * 16^(40-j)) 41 * 10000 by decide +kernel)

set_option maxRecDepth 4096 in
theorem upper_four : (∑ k ∈ range 151, (c k 4 : ℝ)/16^k) < 75/1000000 := by
  rw [replace_sum (N:=150) cv4, real_scaled, div_lt_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show accum (fun j => w4 j * 16^(150-j)) 151 * 1000000 < 75*16^150 by decide +kernel)

theorem pos_four : 0 < c 4 4 := by
  have h : c 4 4 = w4 4 := cv4 4 (by decide)
  rw [h]
  decide +kernel

end OMA.S_mo_456293.FiniteCert

/-! Identification of the certified counts with the walks of the problem statement. -/

namespace OMA.S_mo_456293.Connect

open Finset ConvolutionBound PairWalk WalkSplit GreenBounds

lemma walks_eq_number (k : ℕ) (v : ℤ) : walks 8 k (axis v) = FiniteCert.c k v := by
  rw [axis, walks_eight_axis]
  simp_rw [walks_two_axis]
  rfl

lemma number_bound (v : ℤ) (k : ℕ) :
    (k+4).factorial * FiniteCert.c k v ≤ 256*16^k*k.factorial := by
  have hu (z : ℤ) (j : ℕ) : (j+1)*(signCount j z)^2 ≤ 4^j := by
    rw [← walks_two_axis]
    exact walks_two_bound j z
  exact fourfold _ _ _ _ (hu v) (hu 0) (hu 0) (hu 0) k

lemma green_eq (v : ℤ) : G 8 (axis v) = ∑' i, (FiniteCert.c i v : ℝ)/16^i := by
  unfold G
  simp_rw [walks_eq_number]
  norm_num

lemma fails_of_prefixes
    (hlo : (64/10000:ℝ) < ∑ i ∈ range 41, (FiniteCert.c i 2:ℝ)/16^i)
    (hhi : (∑ i ∈ range 151, (FiniteCert.c i 4:ℝ)/16^i) < 75/1000000)
    (hpos : 0 < FiniteCert.c 4 4) : ¬ (type_of% @OMA.S_mo_456293.main) := by
  have h := green_estimates _ _ (number_bound 2) (number_bound 4) hlo hhi hpos
  rw [← green_eq, ← green_eq] at h
  exact metric_fails h.1 h.2

end OMA.S_mo_456293.Connect

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456293.main) := by
  exact OMA.S_mo_456293.Connect.fails_of_prefixes OMA.S_mo_456293.FiniteCert.lower_two
    OMA.S_mo_456293.FiniteCert.upper_four OMA.S_mo_456293.FiniteCert.pos_four
