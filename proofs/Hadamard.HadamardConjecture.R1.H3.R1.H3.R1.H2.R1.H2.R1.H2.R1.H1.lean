import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Spence matrices of order 4(q²+q+1)

The prime-index construction follows Edward Spence, Canadian Journal of
Mathematics 27 (1975), 555–560, https://doi.org/10.4153/CJM-1975-066-9.
The quadratic character sum below is from Dugongue's Paley II proof
in proofs/Hadamard.HadamardConjecture.R1.H2.lean.
-/

namespace OMA_Hadamard_R1_H2

open Matrix Finset

section CharSums

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The basic character sum: `∑_c χ(c) χ(c + d) = -1` for `d ≠ 0`. -/
lemma sum_chi_mul_chi_add (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ c : F, quadraticChar F c * quadraticChar F (c + d) = -1 := by
  have h1 : ∀ c : F, quadraticChar F c * quadraticChar F (c + d) =
      quadraticChar F (1 + d * c⁻¹) - (if c = 0 then 1 else 0) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp [quadraticChar_zero]
    · have hcd : c + d = c * (1 + d * c⁻¹) := by field_simp
      rw [hcd, map_mul, ← mul_assoc, if_neg hc, sub_zero]
      have hsq : quadraticChar F c * quadraticChar F c = 1 := by
        rw [← sq]; exact quadraticChar_sq_one hc
      rw [hsq, one_mul]
  have hbij : Function.Bijective (fun c : F => 1 + d * c⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have : d * a⁻¹ = d * b⁻¹ := by simpa using hab
    have : a⁻¹ = b⁻¹ := mul_left_cancel₀ hd this
    exact inv_injective this
  have h2 : ∑ c : F, quadraticChar F (1 + d * c⁻¹) = 0 := by
    rw [Fintype.sum_bijective _ hbij (fun c => quadraticChar F (1 + d * c⁻¹))
      (fun e => quadraticChar F e) (fun _ => rfl)]
    exact quadraticChar_sum_zero hF
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_sub_distrib, h2]
  simp

end CharSums
end OMA_Hadamard_R1_H2

/-!
# The Goethals–Seidel array on a finite abelian group

The reflected blocks use `x + y` and `-x - y`, as in the bordered
Goethals–Seidel certificates of Kumar and in Theorems 3 and 7 of Egan,
Kotsireas, London and Ó Catháin, arXiv:2610.27175.
-/

open scoped BigOperators Matrix

namespace HadamardResearch.GoethalsSeidel

abbrev Index (G : Type*) := (G ⊕ G) ⊕ (G ⊕ G)

/-- The four block rows in their represented order. -/
def tag {G : Type*} : Index G → Fin 4
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

/-- The group coordinate of an array index. -/
def point {G : Type*} : Index G → G
  | .inl (.inl x) | .inl (.inr x) | .inr (.inl x) | .inr (.inr x) => x

variable {G : Type*} [AddCommGroup G]

def straight (a : G → ℝ) (x y : G) : ℝ := a (y - x)
def plus (a : G → ℝ) (x y : G) : ℝ := a (x + y)
def minus (a : G → ℝ) (x y : G) : ℝ := a (-x - y)

/-- The group-developed array, with negation as the reversal permutation. -/
def array (a b c d : G → ℝ) : Matrix (Index G) (Index G) ℝ
  | .inl (.inl x), .inl (.inl y) => straight a x y
  | .inl (.inl x), .inl (.inr y) => plus b x y
  | .inl (.inl x), .inr (.inl y) => plus c x y
  | .inl (.inl x), .inr (.inr y) => plus d x y
  | .inl (.inr x), .inl (.inl y) => -plus b x y
  | .inl (.inr x), .inl (.inr y) => straight a x y
  | .inl (.inr x), .inr (.inl y) => minus d x y
  | .inl (.inr x), .inr (.inr y) => -minus c x y
  | .inr (.inl x), .inl (.inl y) => -plus c x y
  | .inr (.inl x), .inl (.inr y) => -minus d x y
  | .inr (.inl x), .inr (.inl y) => straight a x y
  | .inr (.inl x), .inr (.inr y) => minus b x y
  | .inr (.inr x), .inl (.inl y) => -plus d x y
  | .inr (.inr x), .inl (.inr y) => minus c x y
  | .inr (.inr x), .inr (.inl y) => -minus b x y
  | .inr (.inr x), .inr (.inr y) => straight a x y

theorem array_signs (a b c d : G → ℝ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (i j : Index G) : array a b c d i j = 1 ∨ array a b c d i j = -1 := by
  have minus_sign (r : ℝ) (hr : r = 1 ∨ r = -1) : -r = 1 ∨ -r = -1 := by
    rcases hr with h | h <;> simp [h]
  rcases i with (x | x) | (x | x) <;> rcases j with (y | y) | (y | y) <;>
    simp only [array, straight, plus, minus] <;>
    first | exact ha _ | exact hb _ | exact hc _ | exact hd _
          | exact minus_sign _ (hb _) | exact minus_sign _ (hc _) | exact minus_sign _ (hd _)

variable [Fintype G]

/-- The periodic autocorrelation at one shift. -/
def pacf (a : G → ℝ) (t : G) : ℝ := ∑ z, a z * a (z + t)

/-- The sum of the four periodic autocorrelations. -/
def jointPACF (a b c d : G → ℝ) (t : G) : ℝ := pacf a t + pacf b t + pacf c t + pacf d t

private theorem straight_dot (a : G → ℝ) (x y : G) :
    (∑ z, straight a x z * straight a y z) = pacf a (x - y) := by
  unfold pacf straight
  rw [← Equiv.sum_comp (Equiv.subRight x) (fun z => a z * a (z + (x - y)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [Equiv.subRight_apply]
  rw [show z - x + (x - y) = z - y by abel]

private theorem plus_dot (a : G → ℝ) (x y : G) :
    (∑ z, plus a x z * plus a y z) = pacf a (x - y) := by
  unfold pacf plus
  rw [← Equiv.sum_comp (Equiv.addLeft y) (fun z => a z * a (z + (x - y)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change a (x + z) * a (y + z) = a (y + z) * a (y + z + (x - y))
  rw [show y + z + (x - y) = x + z by abel, mul_comm]

private theorem minus_dot (a : G → ℝ) (x y : G) :
    (∑ z, minus a x z * minus a y z) = pacf a (x - y) := by
  unfold pacf minus
  rw [← Equiv.sum_comp (Equiv.subLeft (-x)) (fun z => a z * a (z + (x - y)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [Equiv.subLeft_apply]
  rw [show -x - z + (x - y) = -y - z by abel]

private theorem plus_straight (a b : G → ℝ) (x y : G) :
    (∑ z, plus b x z * straight a y z) = ∑ z, straight a x z * plus b y z := by
  unfold plus straight
  rw [← Equiv.sum_comp (Equiv.addRight (x - y)) (fun z => a (z - x) * b (y + z))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change b (x + z) * a (z - y) = a (z + (x - y) - x) * b (y + (z + (x - y)))
  rw [show z + (x - y) - x = z - y by abel,
    show y + (z + (x - y)) = x + z by abel, mul_comm]

private theorem minus_straight (a b : G → ℝ) (x y : G) :
    (∑ z, minus b x z * straight a y z) = ∑ z, straight a x z * minus b y z := by
  unfold minus straight
  rw [← Equiv.sum_comp (Equiv.addRight (x - y)) (fun z => a (z - x) * b (-y - z))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change b (-x - z) * a (z - y) = a (z + (x - y) - x) * b (-y - (z + (x - y)))
  rw [show z + (x - y) - x = z - y by abel,
    show -y - (z + (x - y)) = -x - z by abel, mul_comm]

private theorem plus_minus_swap (a b : G → ℝ) (x y : G) :
    (∑ z, plus a x z * minus b y z) = ∑ z, plus b x z * minus a y z := by
  unfold plus minus
  rw [← Equiv.sum_comp (Equiv.subLeft (-x - y)) (fun z => b (x + z) * a (-y - z))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [Equiv.subLeft_apply]
  rw [show x + (-x - y - z) = -y - z by abel,
    show -y - (-x - y - z) = x + z by abel, mul_comm]

private theorem minus_minus (a b : G → ℝ) (x y : G) :
    (∑ z, minus b x z * minus a y z) = ∑ z, plus a x z * plus b y z := by
  unfold plus minus
  rw [← Equiv.sum_comp (Equiv.subLeft (-x - y)) (fun z => a (x + z) * b (y + z))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [Equiv.subLeft_apply]
  rw [show x + (-x - y - z) = -y - z by abel,
    show y + (-x - y - z) = -x - z by abel, mul_comm]

private theorem row_dot_le (a b c d : G → ℝ) (i j : Index G) (h : tag i ≤ tag j) :
    (∑ z, array a b c d i z * array a b c d j z) =
      if tag i = tag j then jointPACF a b c d (point i - point j) else 0 := by
  rcases i with (x | x) | (x | x) <;> rcases j with (y | y) | (y | y)
  all_goals simp [tag] at h
  all_goals simp only [Fintype.sum_sum_type, array, tag, point, jointPACF,
    mul_neg, neg_mul, Finset.sum_neg_distrib, straight_dot, plus_dot, minus_dot,
    plus_straight, minus_straight, minus_minus]
  all_goals simp [Fin.ext_iff]
  all_goals first
    | rw [plus_minus_swap c d x y]
    | rw [plus_minus_swap b d x y]
    | rw [plus_minus_swap b c x y]
    | skip
  all_goals ring

theorem row_dot (a b c d : G → ℝ) (i j : Index G) :
    (∑ z, array a b c d i z * array a b c d j z) =
      if tag i = tag j then jointPACF a b c d (point i - point j) else 0 := by
  by_cases h : tag i ≤ tag j
  · exact row_dot_le a b c d i j h
  · have hs := row_dot_le a b c d j i (le_of_not_ge h)
    have hn : tag i ≠ tag j := fun e => h e.le
    have hm : (∑ z, array a b c d i z * array a b c d j z) =
        ∑ z, array a b c d j z * array a b c d i z :=
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [hm, hs, if_neg hn, if_neg (Ne.symm hn)]

/-- The Gram matrix is block diagonal, with the joint periodic autocorrelation
in each of its four blocks. -/
theorem gram (a b c d : G → ℝ) (i j : Index G) :
    (array a b c d * (array a b c d)ᵀ) i j =
      if tag i = tag j then jointPACF a b c d (point i - point j) else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using row_dot a b c d i j

end HadamardResearch.GoethalsSeidel

/-!
# Relative difference sets in Spence's Goethals–Seidel construction

Edward Spence, *Skew-Hadamard matrices of the Goethals–Seidel type*,
Canadian J. Math. 27 (1975), 555–560, §4, https://doi.org/10.4153/CJM-1975-066-9.
The two slices of the relative difference set supply a binary pair with
off-peak autocorrelation sum `2`. The quadratic-character pair on the prime
field supplies `-2`, so their four rows give a Goethals–Seidel array.
-/

open scoped BigOperators Matrix

namespace HadamardResearch.SpenceRDS

open GoethalsSeidel

section Arrays

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Complementary binary rows give a real Hadamard matrix of four times their length. -/
theorem hadamard_of_rows (a b c d : G → ℝ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (h : ∀ t, jointPACF a b c d t = if t = 0 then 4 * (Fintype.card G : ℝ) else 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * Fintype.card G) M := by
  have dot (i j : Index G) : (∑ z, array a b c d i z * array a b c d j z) =
      if i = j then 4 * (Fintype.card G : ℝ) else 0 := by
    rw [row_dot, h]
    rcases i with (x | x) | (x | x) <;> rcases j with (y | y) | (y | y) <;>
      simp [tag, point, Fin.ext_iff, sub_eq_zero]
  let e : Fin (4 * Fintype.card G) ≃ Index G :=
    (Fintype.equivFinOfCardEq (by simp [Index]; omega)).symm
  refine ⟨Matrix.of fun i j => array a b c d (e j) (e i), ?_, ?_⟩
  · intro i j
    simpa using array_signs a b c d ha hb hc hd (e j) (e i)
  · ext i j
    rw [Matrix.mul_apply, Matrix.natCast_apply]
    change (∑ z, array a b c d (e i) (e z) * array a b c d (e j) (e z)) = _
    rw [e.sum_comp (fun z => array a b c d (e i) z * array a b c d (e j) z)]
    simpa [e.injective.eq_iff, Nat.cast_mul] using dot (e i) (e j)

end Arrays

/-- A Boolean incidence function as a `0,1` row. -/
def indicator {X : Type*} (f : X → Bool) (x : X) : ℝ := if f x then 1 else 0

theorem indicator_sq {X : Type*} (f : X → Bool) (x : X) :
    indicator f x * indicator f x = indicator f x := by
  cases h : f x <;> simp [indicator, h]

/-- A Boolean incidence function as a sign row. -/
def row {X : Type*} (f : X → Bool) (x : X) : ℝ := 2 * indicator f x - 1

theorem row_signs {X : Type*} (f : X → Bool) (x : X) : row f x = 1 ∨ row f x = -1 := by
  cases h : f x <;> norm_num [row, indicator, h]

section DifferenceSet

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The indicator correlation identity for a relative difference set in
`ZMod 2 × G` relative to `ZMod 2 × {0}`. -/
def IsRelativeDifferenceSet (q : ℕ) (D : ZMod 2 × G → Bool) : Prop :=
  ∀ t : ZMod 2 × G,
    (∑ x : ZMod 2 × G, indicator D x * indicator D (x + t)) =
      if t = 0 then (q : ℝ)^2
      else if t.2 = 0 then 0 else (q : ℝ) * ((q : ℝ) - 1) / 2

private theorem sum_zmod_two (f : ZMod 2 → ℝ) : (∑ i, f i) = f 0 + f 1 := by
  exact Fin.sum_univ_two (fun i : Fin 2 => f i)

omit [DecidableEq G] in
private theorem count_slices (D : ZMod 2 × G → Bool) (t : G) :
    (∑ x : ZMod 2 × G, indicator D x * indicator D (x + (0,t))) =
    (∑ x : G, indicator D (0,x) * indicator D (0,x+t)) +
    (∑ x : G, indicator D (1,x) * indicator D (1,x+t)) := by
  simp only [Fintype.sum_prod_type, sum_zmod_two, Prod.mk_add_mk, add_zero]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem indicator_slice (D : ZMod 2 × G → Bool) (i : ZMod 2) (x : G) :
    indicator (fun y => D (i,y)) x = indicator D (i,x) := rfl

omit [DecidableEq G] in
private theorem row_pacf (f : G → Bool) (t : G) : pacf (row f) t =
    4 * (∑ x, indicator f x * indicator f (x+t)) -
      4 * (∑ x, indicator f x) + (Fintype.card G : ℝ) := by
  unfold pacf
  calc
    _ = ∑ x, (4 * (indicator f x * indicator f (x+t)) -
        2 * indicator f x - 2 * indicator f (x+t) + 1) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold row
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [show (∑ x, indicator f (x+t)) = ∑ x, indicator f x from
        Equiv.sum_comp (Equiv.addRight t) (indicator f)]
      ring

/-- The two sign slices have joint correlation `2` at every nonzero lag. -/
theorem relative_pair (q : ℕ) (D : ZMod 2 × G → Bool)
    (card : Fintype.card G = q^2 + q + 1) (hD : IsRelativeDifferenceSet q D) (t : G) :
    pacf (row (fun x => D (0,x))) t + pacf (row (fun x => D (1,x))) t =
      if t = 0 then 2 * (Fintype.card G : ℝ) else 2 := by
  have mass := hD (0,0)
  rw [count_slices] at mass
  simp [indicator_sq] at mass
  have ht := hD (0,t)
  rw [count_slices] at ht
  rw [row_pacf, row_pacf, card]
  simp only [indicator_slice]
  push_cast
  by_cases he : t = 0
  · subst t
    simp [indicator_sq]
    ring
  · have nz : ((0,t) : ZMod 2 × G) ≠ 0 := fun e => he (congrArg Prod.snd e)
    simp [he, nz] at ht
    simp [he]
    linear_combination 4 * ht - 4 * mass

end DifferenceSet

section Character

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

def character (x : F) : ℝ := (quadraticChar F x : ℝ)

def delta (x : F) : ℝ := if x = 0 then 1 else 0

private theorem character_signs (x : F) (hx : x ≠ 0) :
    character F x = 1 ∨ character F x = -1 := by
  rcases quadraticChar_dichotomy hx with h | h <;> simp [character, h]

theorem character_rows (hF : ringChar F ≠ 2) :
    ∃ a b : F → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      ∀ t, pacf a t + pacf b t = if t = 0 then 2 * (Fintype.card F : ℝ) else -2 := by
  refine ⟨fun x => character F x + delta F x, fun x => character F x - delta F x, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [hx, character, delta]
    · simpa [delta, hx] using character_signs F x hx
  · intro x
    by_cases hx : x = 0
    · simp [hx, character, delta]
    · simpa [delta, hx] using character_signs F x hx
  · intro t
    have polar :
        pacf (fun x => character F x + delta F x) t +
          pacf (fun x => character F x - delta F x) t =
          2 * (pacf (character F) t + pacf (delta F) t) := by
      simp only [pacf, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [polar]
    by_cases ht : t = 0
    · subst t
      have point (x : F) : character F x * character F x + delta F x * delta F x = 1 := by
        by_cases hx : x = 0
        · simp [hx, character, delta]
        · rcases character_signs F x hx with hs | hs <;> simp [hs, delta, hx]
      simp [pacf, ← Finset.sum_add_distrib, point]
    · have hc : pacf (character F) t = -1 := by
        unfold pacf character
        exact_mod_cast OMA_Hadamard_R1_H2.sum_chi_mul_chi_add hF ht
      have hd : pacf (delta F) t = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : x = 0 <;> simp [delta, hx, ht]
      simp [hc, hd, ht]

end Character

/-- A Spence relative difference set over the prime index gives the matrix. -/
theorem hadamard_of_prime_relative_set {q k : ℕ} [Fact k.Prime]
    (hk : k = q^2 + q + 1) (hodd : k ≠ 2)
    (D : ZMod 2 × ZMod k → Bool) (hD : IsRelativeDifferenceSet q D) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  have card : Fintype.card (ZMod k) = q^2 + q + 1 := (ZMod.card k).trans hk
  have hc : ringChar (ZMod k) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a, b, ha, hb, hab⟩ := character_rows (ZMod k) hc
  have h := hadamard_of_rows a b (row fun x => D (0,x)) (row fun x => D (1,x))
    ha hb (row_signs _) (row_signs _) (fun t => by
      unfold jointPACF
      have hpos := relative_pair q D card hD t
      have hneg := hab t
      by_cases ht : t = 0 <;> simp [ht] at hpos hneg ⊢ <;> linarith)
  rwa [ZMod.card] at h

end HadamardResearch.SpenceRDS

/-!
# Linear forms for Spence's relative difference sets

A scalar multiple of the argument preserves the kernel of an `F`-linear
functional. A nonscalar multiplier gives an independent functional, so every
pair of values has exactly `|F|` preimages in a cubic extension.
-/

open scoped BigOperators

namespace HadamardResearch.SpenceRDS

section LinearFibers

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

private def fiberEquiv (L : V →ₗ[F] W) (x : V) (y : W) (hx : L x = y) :
    L.ker ≃ {v : V // L v = y} where
  toFun v := ⟨(v : V) + x, by simp [LinearMap.mem_ker.mp v.property, hx]⟩
  invFun v := ⟨(v : V) - x, by simp [LinearMap.mem_ker, v.property, hx]⟩
  left_inv v := Subtype.ext (add_sub_cancel_right (v : V) x)
  right_inv v := Subtype.ext (sub_add_cancel (v : V) x)

/-- Sum any function after composition with a surjective linear map on finite spaces. -/
theorem sum_linear_fibers [Fintype V] [Fintype W] (L : V →ₗ[F] W)
    (surj : Function.Surjective L) (f : W → ℝ) :
    (∑ v : V, f (L v)) = (Nat.card L.ker : ℝ) * ∑ w : W, f w := by
  classical
  let e := Equiv.sigmaFiberEquiv (fun v : V => L v)
  have count (w : W) : Fintype.card {v : V // L v = w} = Nat.card L.ker := by
    obtain ⟨v, hv⟩ := surj w
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (fiberEquiv L v w hv)).symm
  rw [← e.sum_comp (fun v => f (L v)), Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hf (v : {v : V // L v = w}) : f (L (e ⟨w,v⟩)) = f w := congrArg f v.property
  rw [Finset.sum_congr rfl (fun v _ => hf v), Finset.sum_const, Finset.card_univ,
    count, nsmul_eq_mul]

end LinearFibers

section Cubic

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The two linear functionals whose fibers determine the relative differences. -/
def linearPair (L : K →ₗ[F] F) (u : K) : K →ₗ[F] F × F :=
  L.prod (L.comp (LinearMap.mulLeft F u))

/-- Multiplication by a nonscalar element makes the two forms independent. -/
theorem linearPair_surjective (L : K →ₗ[F] F) (hL : L ≠ 0) (u : K)
    (hu : ∀ c : F, u ≠ algebraMap F K c) : Function.Surjective (linearPair L u) := by
  obtain ⟨x, hx⟩ : ∃ x : K, L x ≠ 0 := by
    by_contra! h
    apply hL
    ext v
    simpa using h v
  let x₀ : K := (L x)⁻¹ • x
  have h₀ : L x₀ = 1 := by simp [x₀, hx]
  let c : F := L (u*x₀)
  obtain ⟨y, hy, hyu⟩ : ∃ y : K, L y = 0 ∧ L (u*y) ≠ 0 := by
    by_contra! hn
    have hdep (v : K) : L (u*v) = L v * c := by
      have hd := hn (v - L v • x₀) (by simp [h₀])
      rwa [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hd
    have hz (v : K) : L ((u - algebraMap F K c) * v) = 0 := by
      rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul, hdep, mul_comm c, sub_self]
    have hbad := hz ((u - algebraMap F K c)⁻¹ * x)
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (hu c)), one_mul] at hbad
    exact hx hbad
  rintro ⟨a,b⟩
  refine ⟨a • x₀ + ((b - a*c) / L (u*y)) • y, ?_⟩
  change (L _, L (u * _)) = (a,b)
  apply Prod.ext
  · simp [h₀, hy]
  · simp only [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hyu]
    change a*c + (b - a*c) = b
    ring

variable [Fintype F] [Fintype K] [FiniteDimensional F K]

/-- A function of the two values of a nonscalar pair sums with multiplicity `|F|`
in a degree-three extension. -/
theorem sum_cubic_linear_pair (L : K →ₗ[F] F) (hL : L ≠ 0) (u : K)
    (hu : ∀ c : F, u ≠ algebraMap F K c) (dim : Module.finrank F K = 3)
    (f : F × F → ℝ) :
    (∑ x : K, f (L x, L (u*x))) = (Fintype.card F : ℝ) * ∑ p : F × F, f p := by
  classical
  let P := linearPair L u
  have hs : Function.Surjective P := linearPair_surjective L hL u hu
  change (∑ x, f (P x)) = _
  rw [sum_linear_fibers P hs]
  have hdim := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod, Module.finrank_self,
    dim] at hdim
  have hd : Module.finrank F P.ker = 1 := by omega
  have hc : Nat.card P.ker = Fintype.card F := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hd, pow_one]
  rw [hc]

end Cubic

end HadamardResearch.SpenceRDS

/-!
# The two projective sign rows in Spence's construction

Choose multiplicative representatives of the lines over the base field. A
nonzero linear form gives a ternary character row and a disjoint indicator of
its zeros. Their sum and difference are signs. For a nontrivial shift, joint
linear fibers give correlations `0` and `1`, respectively.
-/

open scoped BigOperators

namespace HadamardResearch.SpenceRDS

open GoethalsSeidel

section ProjectiveCoordinates

variable {F K G : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup G]

/-- A subgroup of unit representatives for the projective lines over `F`. -/
structure ProjectiveCoordinates where
  units : Multiplicative G →* Kˣ
  bijective : Function.Bijective fun p : Fˣ × G =>
    Units.map (algebraMap F K).toMonoidHom p.1 * units (Multiplicative.ofAdd p.2)

variable (r : ProjectiveCoordinates (F := F) (K := K) (G := G))

def ProjectiveCoordinates.point (x : G) : K := r.units (Multiplicative.ofAdd x)

theorem ProjectiveCoordinates.point_add (x t : G) : r.point (x+t) = r.point x * r.point t := by
  exact congrArg Units.val (map_mul r.units (Multiplicative.ofAdd x) (Multiplicative.ofAdd t))

theorem ProjectiveCoordinates.nonscalar {t : G} (ht : t ≠ 0) (a : F) :
    r.point t ≠ algebraMap F K a := by
  intro h
  have ha : a ≠ 0 := by
    rintro rfl
    exact (r.units (Multiplicative.ofAdd t)).ne_zero (h.trans (map_zero _))
  have e : (1, t) = ((Units.mk0 a ha : Fˣ), (0 : G)) := r.bijective.injective (by
    apply Units.ext
    simpa [ProjectiveCoordinates.point] using h)
  exact ht (congrArg Prod.snd e)

private noncomputable def unitsOptionEquiv : Option Kˣ ≃ K :=
  Equiv.ofBijective (fun | none => 0 | some u => (u : K)) (by
    constructor
    · rintro (_ | u) (_ | v) h
      · rfl
      · exact (v.ne_zero h.symm).elim
      · exact (u.ne_zero h).elim
      · exact congrArg some (Units.ext h)
    · intro x
      by_cases hx : x = 0
      · exact ⟨none, hx.symm⟩
      · exact ⟨some (Units.mk0 x hx), rfl⟩)

variable [Fintype F] [Fintype K] [Fintype G]

theorem sum_projective_mul (L : K →ₗ[F] F) (t : G) (f : F → F → ℝ)
    (hf : ∀ a : F, a ≠ 0 → ∀ x y : F, f (a*x) (a*y) = f x y) :
    (∑ v : K, f (L v) (L (r.point t * v))) = f 0 0 +
      ((Fintype.card F - 1 : ℕ) : ℝ) * ∑ x : G, f (L (r.point x)) (L (r.point (x+t))) := by
  classical
  let e : Fˣ × G ≃ Kˣ := Equiv.ofBijective _ r.bijective
  have scale (a : Fˣ) (x : G) :
      f (L (e (a,x))) (L (r.point t * (e (a,x) : K))) =
        f (L (r.point x)) (L (r.point (x+t))) := by
    change f (L (algebraMap F K (a : F) * r.point x))
      (L (r.point t * (algebraMap F K (a : F) * r.point x))) = _
    rw [show r.point t * (algebraMap F K (a : F) * r.point x) =
      algebraMap F K (a : F) * r.point (x+t) by rw [r.point_add]; ring]
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul]
    exact hf _ a.ne_zero _ _
  rw [← (unitsOptionEquiv (K := K)).sum_comp (fun v => f (L v) (L (r.point t * v))),
    Fintype.sum_option]
  change f (L 0) (L (r.point t * 0)) + (∑ u : Kˣ, f (L u) (L (r.point t * u))) = _
  rw [mul_zero, map_zero, ← e.sum_comp (fun u : Kˣ => f (L u) (L (r.point t * u))),
    Fintype.sum_prod_type]
  simp only [scale, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_units]

variable [DecidableEq F] [DecidableEq G] [FiniteDimensional F K]

include r in
/-- The two signs obtained from projective quadratic-character values have
constant combined off-peak autocorrelation `2`. -/
theorem projective_rows (L : K →ₗ[F] F) (hL : L ≠ 0) (dim : Module.finrank F K = 3)
    (hF : ringChar F ≠ 2) :
    ∃ a b : G → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      ∀ t, pacf a t + pacf b t = if t = 0 then 2 * (Fintype.card G : ℝ) else 2 := by
  let c (x : G) : ℝ := character F (L (r.point x))
  let z (x : G) : ℝ := delta F (L (r.point x))
  have signs (x : G) : (c x = 0 ∧ z x = 1) ∨ ((c x = 1 ∨ c x = -1) ∧ z x = 0) := by
    by_cases hx : L (r.point x) = 0
    · exact Or.inl (by simp [c, z, character, delta, hx])
    · refine Or.inr ⟨?_, by simp [z, delta, hx]⟩
      rcases quadraticChar_dichotomy hx with h | h
      · left
        unfold c character
        exact_mod_cast h
      · right
        unfold c character
        exact_mod_cast h
  refine ⟨fun x => c x + z x, fun x => c x - z x, ?_, ?_, ?_⟩
  · intro x
    rcases signs x with ⟨h₁,h₂⟩ | ⟨h₁ | h₁,h₂⟩ <;> simp [h₁,h₂]
  · intro x
    rcases signs x with ⟨h₁,h₂⟩ | ⟨h₁ | h₁,h₂⟩ <;> simp [h₁,h₂]
  intro t
  have polar : pacf (fun x => c x + z x) t + pacf (fun x => c x - z x) t =
      2 * (pacf c t + pacf z t) := by
    simp only [pacf, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [polar]
  by_cases ht : t = 0
  · subst t
    have hs (x : G) : c x * c x + z x * z x = 1 := by
      rcases signs x with ⟨h₁,h₂⟩ | ⟨h₁ | h₁,h₂⟩ <;> simp [h₁,h₂]
    simp [pacf, ← Finset.sum_add_distrib, hs]
  have sumχ : (∑ x : F, character F x) = 0 := by
    unfold character
    exact_mod_cast quadraticChar_sum_zero hF
  have sumδ : (∑ x : F, delta F x) = 1 := by simp [delta]
  have weightedχ (a : F) (ha : a ≠ 0) (x y : F) :
      character F (a*x) * character F (a*y) = character F x * character F y := by
    have hs : (character F a)^2 = 1 := by
      unfold character
      exact_mod_cast quadraticChar_sq_one ha
    have hm (t : F) : character F (a*t) = character F a * character F t := by
      simp [character, map_mul]
    rw [hm, hm]
    calc
      _ = (character F a)^2 * (character F x * character F y) := by ring
      _ = _ := by rw [hs, one_mul]
  have weightedδ (a : F) (ha : a ≠ 0) (x y : F) :
      delta F (a*x) * delta F (a*y) = delta F x * delta F y := by
    simp [delta, mul_eq_zero, ha]
  have hc₁ := sum_projective_mul r L t (fun x y => character F x * character F y) weightedχ
  have hz₁ := sum_projective_mul r L t (fun x y => delta F x * delta F y) weightedδ
  have hc₂ := sum_cubic_linear_pair L hL (r.point t) (r.nonscalar ht) dim
    (fun p => character F p.1 * character F p.2)
  have hz₂ := sum_cubic_linear_pair L hL (r.point t) (r.nonscalar ht) dim
    (fun p => delta F p.1 * delta F p.2)
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sumχ, sumδ,
    mul_zero, mul_one] at hc₂ hz₂
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hcardReal : (1 : ℝ) < Fintype.card F := by exact_mod_cast hcard
  have hcoef : (Fintype.card F : ℝ) - 1 ≠ 0 := (sub_pos.mpr hcardReal).ne'
  have hχ : pacf c t = 0 := by
    rw [hc₂] at hc₁
    have hz : character F 0 = 0 := by simp [character]
    simp only [hz, zero_add, Nat.cast_sub hcard.le, Nat.cast_one,
      Finset.sum_const_zero, mul_zero] at hc₁
    exact (mul_eq_zero.mp hc₁.symm).resolve_left hcoef
  have hδ : pacf z t = 1 := by
    rw [hz₂] at hz₁
    have hzero : delta F 0 = 1 := by simp [delta]
    simp only [hzero, one_mul, Nat.cast_sub hcard.le, Nat.cast_one] at hz₁
    change (Fintype.card F : ℝ) = 1 + ((Fintype.card F : ℝ) - 1) * pacf z t at hz₁
    apply mul_left_cancel₀ hcoef
    rw [mul_one]
    linarith
  simp [hχ, hδ, ht]

end ProjectiveCoordinates

end HadamardResearch.SpenceRDS

/-!
# Spence's construction at prime indices `q² + q + 1`

Over the cubic field extension, the multiplicative group splits into scalar
units and a cyclic complement of order `q² + q + 1` when this order is prime.
The two rows developed from the projective quadratic character have combined
off-peak correlation `2`. A quadratic-character pair on the prime index has
combined off-peak correlation `-2`.
-/

open scoped BigOperators

namespace HadamardResearch.SpenceRDS

section Cubic

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [FiniteDimensional F K]

/-- Split the extension's unit group into scalar units and projective representatives. -/
noncomputable def cubicCoordinates {k : ℕ} [Fact k.Prime]
    (hk : k = (Fintype.card F)^2 + Fintype.card F + 1)
    (dim : Module.finrank F K = 3) : ProjectiveCoordinates (F := F) (K := K) (G := ZMod k) := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hqsub : 0 < q-1 := by omega
  let g := Classical.choose (IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ))
  have hg := Classical.choose_spec (IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ))
  have cardK : Nat.card Kˣ = (q-1)*k := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F), dim,
      Nat.card_eq_fintype_card, hk]
    change q^3 - 1 = (q-1)*(q^2+q+1)
    rw [Nat.sub_mul, one_mul]
    have h : q*(q^2+q+1) = q^3+(q^2+q) := by ring
    rw [h]
    omega
  let T := Subgroup.zpowers (g^(q-1))
  have cardT : Nat.card T = k := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hqsub.ne']
    · rw [hg, cardK, Nat.mul_div_cancel_left _ hqsub]
    · rw [hg, cardK]
      exact dvd_mul_right (q-1) k
  let scalar : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  have scalar_inj : Function.Injective scalar := by
    intro a b h
    apply Units.ext
    exact (algebraMap F K).injective (congrArg Units.val h)
  let eF := MonoidHom.ofInjective scalar_inj
  have cardS : Nat.card scalar.range = q-1 := by
    rw [← Nat.card_congr eF.toEquiv, Nat.card_units, Nat.card_eq_fintype_card]
  have hlt : q-1 < k := by
    change k = q^2+q+1 at hk
    omega
  have coprime : (q-1).Coprime k := by
    apply Nat.Coprime.symm
    refine (Fact.out : k.Prime).coprime_iff_not_dvd.mpr ?_
    exact fun h => not_le_of_gt hlt (Nat.le_of_dvd hqsub h)
  have compl : scalar.range.IsComplement' T :=
    Subgroup.isComplement'_of_coprime (by rw [cardS, cardT, cardK]) (by rwa [cardS, cardT])
  let : IsCyclic T := isCyclic_of_prime_card cardT
  have gen := IsCyclic.exists_generator (α := T)
  let eT : Multiplicative (ZMod k) ≃* T :=
    zmodMulEquivOfGenerator (Classical.choose_spec gen) cardT
  refine ⟨T.subtype.comp eT.toMonoidHom, ?_⟩
  let e : Fˣ × ZMod k ≃ scalar.range × T :=
    eF.toEquiv.prodCongr (Multiplicative.ofAdd.trans eT.toEquiv)
  exact (show Function.Bijective (fun p : scalar.range × T => (p.1 : Kˣ) * p.2) from compl).comp
    e.bijective

/-- The Goethals–Seidel construction from a cubic extension and a prime index. -/
theorem hadamard_of_cubic {k : ℕ} [Fact k.Prime] (hF : ringChar F ≠ 2)
    (hk : k = (Fintype.card F)^2 + Fintype.card F + 1) (dim : Module.finrank F K = 3) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  classical
  let r := cubicCoordinates (K := K) hk dim
  have hodd : ringChar (ZMod k) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  obtain ⟨a,b,ha,hb,hab⟩ := character_rows (ZMod k) hodd
  obtain ⟨c,d,hc,hd,hcd⟩ := projective_rows r (Algebra.trace F K)
    (Algebra.trace_ne_zero F K) dim hF
  have h := hadamard_of_rows a b c d ha hb hc hd (fun t => by
    unfold GoethalsSeidel.jointPACF
    have hneg := hab t
    have hpos := hcd t
    by_cases ht : t = 0 <;> simp [ht] at hneg hpos ⊢ <;> linarith)
  rwa [ZMod.card] at h

end Cubic

/-- Spence's prime-index family from an odd prime power. -/
theorem quadratic_order {q : ℕ} (power : IsPrimePow q) (odd : Odd q)
    (prime : Nat.Prime (q^2+q+1)) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (q^2+q+1)) M := by
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff _).mp power
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime ((p^a)^2+p^a+1)) := ⟨prime⟩
  let F := GaloisField p a
  let K := GaloisField p (a * 3)
  have dimF : Module.finrank (ZMod p) F = a := GaloisField.finrank p ha.ne'
  have dimK : Module.finrank (ZMod p) K = a*3 := GaloisField.finrank p (by omega)
  obtain ⟨emb⟩ : Nonempty (F →ₐ[ZMod p] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rw [dimF, dimK]; exact dvd_mul_right a 3)
  algebraize [emb.toRingHom]
  classical
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  let : FiniteDimensional F K := inferInstance
  have dim : Module.finrank F K = 3 := by
    have ht := Module.finrank_mul_finrank (ZMod p) F K
    rw [dimF, dimK] at ht
    exact Nat.eq_of_mul_eq_mul_left ha ht
  have card : Fintype.card F = p^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p a ha.ne'
  have oddChar : ringChar F ≠ 2 := by
    intro h
    have he := FiniteField.even_card_of_char_two h
    rw [card] at he
    exact (Nat.not_odd_iff.mpr he) odd
  exact hadamard_of_cubic (K := K) oddChar (by rw [card]) dim

/-- A prime index congruent to three modulo four that escapes both Paley tests. -/
theorem order6892 : ∃ M, Hadamard.IsHadamard' (n := 6892) M := by
  exact quadratic_order (q := 41) (by decide : Nat.Prime 41).isPrimePow (by decide)
    (by decide +kernel)

end HadamardResearch.SpenceRDS

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q hq odd prime
  exact HadamardResearch.SpenceRDS.quadratic_order hq odd prime
