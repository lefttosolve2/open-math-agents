import Mathlib

/-!
# Frobenius algebras with identical syzygy dimensions

Source: https://mathoverflow.net/questions/280138
Credit: @treybeathard-jpg

Over F₃ take the two split local algebras with basis 1,x,y,z and
products x²=z, y²=±z, xy=xz=yz=z²=0. They are commutative Frobenius,
and both dimension profiles in the question coincide. In characteristic
three one quadratic form is isotropic and the other is anisotropic.

The Betti numbers for both minimal resolutions are the dimensions of
a single normalized bar homology: use Tor over A for the residue field
and Tor over Aᵉ for the diagonal module with coefficients in the residue
field of Aᵉ. The endpoint terms in both normalized differentials vanish.
The dimensions of successive syzygies follow by subtracting the previous
syzygy dimension from the dimension of the next free cover.
-/

namespace OMA.S_mo_280138

abbrev K := ZMod 3

def Rad (_s : K) := Fin 3 → K

instance (s : K) : AddCommGroup (Rad s) := inferInstanceAs (AddCommGroup (Fin 3 → K))

instance (s : K) : Module K (Rad s) := inferInstanceAs (Module K (Fin 3 → K))

def radMul (s : K) (a b : Rad s) (i : Fin 3) : K :=
  if i = 2 then a 0 * b 0 + s * a 1 * b 1 else 0

instance (s : K) : Mul (Rad s) := ⟨radMul s⟩

instance (s : K) : NonUnitalCommRing (Rad s) where
  mul_assoc a b c := by
    funext i
    change radMul s (radMul s a b) c i = radMul s a (radMul s b c) i
    simp [radMul]
  zero_mul a := by
    funext i
    change radMul s (fun _ => 0) a i = 0
    simp [radMul]
  mul_zero a := by
    funext i
    change radMul s a (fun _ => 0) i = 0
    simp [radMul]
  left_distrib a b c := by
    funext i
    change radMul s a (fun j => b j + c j) i = radMul s a b i + radMul s a c i
    by_cases hi : i = 2
    · simp [radMul, hi]
      ring
    · simp [radMul, hi]
  right_distrib a b c := by
    funext i
    change radMul s (fun j => a j + b j) c i = radMul s a c i + radMul s b c i
    by_cases hi : i = 2
    · simp [radMul, hi]
      ring
    · simp [radMul, hi]
  mul_comm a b := by
    funext i
    change radMul s a b i = radMul s b a i
    by_cases hi : i = 2
    · simp [radMul, hi]
      ring
    · simp [radMul, hi]

instance (s : K) : IsScalarTower K (Rad s) (Rad s) where
  smul_assoc a b c := by
    funext i
    change radMul s (fun j => a * b j) c i = a * radMul s b c i
    by_cases hi : i = 2
    · simp [radMul, hi]
      ring
    · simp [radMul, hi]

instance (s : K) : SMulCommClass K (Rad s) (Rad s) where
  smul_comm a b c := by
    funext i
    change a * radMul s b c i = radMul s b (fun j => a * c j) i
    by_cases hi : i = 2
    · simp [radMul, hi]
      ring
    · simp [radMul, hi]

abbrev Alg (s : K) := Unitization K (Rad s)

def pairing (s : K) (a b : Alg s) : K := (a * b).snd 2

def coeff (s : K) (z x y : Fin 3) : K :=
  if z = 2 ∧ x = y then
    if x = 0 then 1 else if x = 1 then s else 0
  else 0

def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 3 × Word n

instance (n : ℕ) : Fintype (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact @instFintypeProd (Fin 3) (Word n) _ ih

instance (n : ℕ) : DecidableEq (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact @instDecidableEqProd (Fin 3) (Word n) _ ih

def bar (s : K) : (n : ℕ) → Matrix (Word n) (Word (n + 1)) K
  | 0 => 0
  | n + 1 => fun (z, v) (x, y, w) =>
    (if v = w then coeff s z x y else 0) -
    (if z = x then bar s n v (y, w) else 0)

noncomputable def betti (s : K) (n : ℕ) : ℕ :=
  Fintype.card (Word n) -
    (if n = 0 then 0 else (bar s (n - 1)).rank) - (bar s n).rank

noncomputable def syzygy (s : K) (freeDim startDim : ℕ) : ℕ → ℕ
  | 0 => startDim
  | n + 1 => freeDim * betti s n - syzygy s freeDim startDim n

theorem main :
    (¬ Nonempty (Alg (-1) ≃ₐ[K] Alg 1)) ∧
    (∀ s : K, IsLocalRing (Alg s) ∧ Module.finrank K (Alg s) = 4) ∧
    (∀ s : K, s ≠ 0 → ∀ a : Alg s, (∀ b, pairing s a b = 0) → a = 0) ∧
    (∀ n, syzygy (-1) 4 1 n = syzygy 1 4 1 n ∧
          syzygy (-1) 16 4 n = syzygy 1 16 4 n) := by
  sorry

end OMA.S_mo_280138
