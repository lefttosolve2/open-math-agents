import OMAReductions.R_oeis_a401899_R1
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
Scale the transfer factors by two and negate the polynomial variable. The
resulting integer polynomial entries have nonnegative coefficients. For each
ordinary length, a checked Bézout identity modulo an odd prime rules out a
common real root. The large-base integer checks preserve individual polynomial
coefficients. At the three exceptional lengths, strip the verified root at one
and check that the quotients have no other common root.
-/

open OMA.S_oeis_a401899 Polynomial

namespace A401899TransferCertificate

private lemma fibonacci_step (k : ℕ) : fibStr k <+: fibStr (k + 1) := by
  cases k with
  | zero => exact ⟨[1], rfl⟩
  | succ k => exact ⟨fibStr k, rfl⟩

private lemma fibonacci_prefix {k l : ℕ} (h : k ≤ l) : fibStr k <+: fibStr l := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step l h ih => exact ih.trans (fibonacci_step l)

private lemma fibonacci_length : ∀ k : ℕ, k + 1 ≤ (fibStr k).length
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    rw [fibStr, List.length_append]
    have h := fibonacci_length (k + 1)
    have h' := fibonacci_length k
    omega

private lemma prefix_getD {u v : List ℕ} (h : u <+: v) {j : ℕ}
    (hj : j < u.length) : u.getD j 0 = v.getD j 0 := by
  obtain ⟨rest, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

set_option maxRecDepth 4096 in
/-- A fixed 610-letter block suffices for the full range in the finite check. -/
theorem fibonacci_word_bounded {j : ℕ} (hj : j < 400) :
    fibWord j = (fibStr 13).getD j 0 := by
  unfold fibWord
  by_cases h : j + 2 ≤ 13
  · exact prefix_getD (fibonacci_prefix h) (by have := fibonacci_length (j+2); omega)
  · exact (prefix_getD (fibonacci_prefix (show 13 ≤ j + 2 by omega))
      (hj.trans_le (by decide : 400 ≤ (fibStr 13).length))).symm

/-- A coprime reduction with preserved degrees rules out a common real root. -/
theorem no_common_real_root {K : Type*} [Field K] (φ : ℤ →+* K)
    (f g : ℤ[X]) (hf : f ≠ 0)
    (hfd : (f.map φ).natDegree = f.natDegree)
    (hgd : (g.map φ).natDegree = g.natDegree)
    (hcop : IsCoprime (f.map φ) (g.map φ)) (r : ℝ) :
    ¬ ((f.map (Int.castRingHom ℝ)).eval r = 0 ∧
       (g.map (Int.castRingHom ℝ)).eval r = 0) := by
  let toReal := Int.castRingHom ℝ
  have hmod : (f.map φ).resultant (g.map φ) ≠ 0 :=
    fun hz => (resultant_eq_zero_iff.mp hz).2 hcop
  change resultant (f.map φ) (g.map φ) _ _ ≠ 0 at hmod
  rw [hfd, hgd, resultant_map_map] at hmod
  have hres : f.resultant g ≠ 0 := fun hz => hmod (by rw [hz, map_zero])
  have hreal : (f.map toReal).resultant (g.map toReal) ≠ 0 := by
    change resultant (f.map toReal) (g.map toReal) _ _ ≠ 0
    rw [natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_map_eq_of_injective Int.cast_injective, resultant_map_map]
    exact fun hz => hres (Int.cast_injective (hz.trans (map_zero toReal).symm))
  rintro ⟨hrf, hrg⟩
  apply hreal
  apply resultant_eq_zero_iff.mpr
  refine ⟨Or.inl ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hf), ?_⟩
  rintro ⟨u, v, huv⟩
  have h := congrArg (eval r) huv
  simp [eval_add, eval_mul, hrf, hrg, toReal] at h

structure Entries (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

def Entries.matrix {R : Type*} (m : Entries R) : Matrix (Fin 2) (Fin 2) R :=
  !![m.a, m.b; m.c, m.d]

def weight {R : Type*} [One R] [OfNat R 2] (bit : ℕ) : R :=
  if bit = 0 then 2 else 1

def advance {R : Type*} [Ring R] (x : R) (m : Entries R) (bit : ℕ) : Entries R :=
  let t : R := weight bit
  ⟨(2 - t*x)*m.a + t*m.c, (2 - t*x)*m.b + t*m.d,
     -2*x*m.a + 2*m.c, -2*x*m.b + 2*m.d⟩

def run {R : Type*} [Ring R] (x : R) (word : List ℕ) : Entries R :=
  word.foldl (advance x) ⟨1, 0, 0, 1⟩

def word (n : ℕ) : List ℕ := (List.range n).map ((fibStr 13).getD · 0)

noncomputable def transfer (n : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((List.range n).map fun j =>
    let s : ℝ := if fibWord j = 0 then 1 else 1/2
    (!![1-s*r, s; -r, 1] : Matrix (Fin 2) (Fin 2) ℝ)).reverse.prod

private lemma step_matrix (r : ℝ) (m : Entries ℝ) (bit : ℕ) :
    (advance r m bit).matrix =
      (2 : ℝ) • (!![1-(if bit = 0 then 1 else 1/2)*r, (if bit = 0 then 1 else 1/2);
                       -r, 1] : Matrix (Fin 2) (Fin 2) ℝ) * m.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> by_cases h : bit = 0 <;>
    simp [advance, Entries.matrix, weight, h, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;>
    (ring_nf; simp)

noncomputable def factor (r : ℝ) (bit : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s : ℝ := if bit = 0 then 1 else 1/2
  !![1-s*r, s; -r, 1]

private lemma fold_matrix (r : ℝ) (bits : List ℕ) (m : Entries ℝ) :
    (bits.foldl (advance r) m).matrix =
      (2 : ℝ)^bits.length • ((bits.map (factor r)).reverse.prod * m.matrix) := by
  induction bits generalizing m with
  | nil => simp
  | cons bit bits ih =>
    rw [List.foldl_cons, ih, step_matrix]
    simp only [List.length_cons, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, factor]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_assoc]

theorem run_real_transfer (n : ℕ) (hn : n ≤ 400) (r : ℝ) :
    (run r (word n)).matrix = (2 : ℝ)^n • transfer n r := by
  have identity : (⟨1, 0, 0, 1⟩ : Entries ℝ).matrix = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Entries.matrix]
  unfold run
  rw [fold_matrix, identity]
  simp only [mul_one, word, List.length_map, List.length_range, transfer, List.map_map]
  congr 3
  apply List.map_congr_left
  intro j hj
  change factor r ((fibStr 13).getD j 0) = _
  rw [← fibonacci_word_bounded ((List.mem_range.mp hj).trans_le hn)]
  rfl

def Entries.map {R S : Type*} (f : R → S) (m : Entries R) : Entries S :=
  ⟨f m.a, f m.b, f m.c, f m.d⟩

private lemma advance_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (x : R) (m : Entries R) (bit : ℕ) :
    (advance x m bit).map f = advance (f x) (m.map f) bit := by
  have htwo : f (2 : R) = 2 := by
    simpa only [Nat.cast_ofNat] using map_natCast f 2
  by_cases h : bit = 0 <;> simp [advance, Entries.map, weight, h, htwo]

theorem run_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R)
    (bits : List ℕ) : (run x bits).map f = run (f x) bits := by
  have fold (m : Entries R) :
      (bits.foldl (advance x) m).map f = bits.foldl (advance (f x)) (m.map f) := by
    induction bits generalizing m with
    | nil => rfl
    | cons bit bits ih => simp only [List.foldl_cons, ih, advance_map]
  simpa [run, Entries.map] using fold (⟨1, 0, 0, 1⟩ : Entries R)

noncomputable def polynomial (n : ℕ) : Entries ℤ[X] := run X (word n)

theorem evaluate_polynomial (n : ℕ) (hn : n ≤ 400) (r : ℝ) :
    ((polynomial n).map (eval₂RingHom (Int.castRingHom ℝ) r)).matrix =
      (2 : ℝ)^n • transfer n r := by
  unfold polynomial
  rw [run_map, show eval₂RingHom (Int.castRingHom ℝ) r X = r from eval₂_X _ _]
  exact run_real_transfer n hn r

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
private theorem integer_witness (n : ℕ) (hn : n ∈ [33, 53, 106]) :
    run (1 : ℤ) (word n) = ⟨(2 : ℤ)^n, 0, 0, (2 : ℤ)^n⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> decide +kernel

theorem singleton_witness (n : ℕ) (hn : n ∈ [33, 53, 106]) : transfer n 1 = 1 := by
  have hbound : n ≤ 400 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have hz := congrArg (Entries.map (Int.castRingHom ℝ)) (integer_witness n hn)
  rw [run_map, map_one] at hz
  have hscale : (2 : ℝ)^n • transfer n 1 = (2 : ℝ)^n • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← run_real_transfer n hbound 1, hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Entries.matrix, Entries.map, smul_eq_mul, map_pow]
  exact (smul_right_injective (Matrix (Fin 2) (Fin 2) ℝ)
    (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))) hscale

noncomputable def firstPolynomial (n : ℕ) : ℤ[X] :=
  (polynomial n).a - C ((2 : ℤ)^n)

noncomputable def secondPolynomial (n s t : ℕ) : ℤ[X] :=
  (polynomial n).b + C (s : ℤ) * (polynomial n).c +
    C (t : ℤ) * ((polynomial n).d - C ((2 : ℤ)^n))

theorem identity_implies_common_root (n s t : ℕ) (hn : n ≤ 400) (r : ℝ)
    (hr : transfer n r = 1) :
    ((firstPolynomial n).map (Int.castRingHom ℝ)).eval r = 0 ∧
    ((secondPolynomial n s t).map (Int.castRingHom ℝ)).eval r = 0 := by
  have h := evaluate_polynomial n hn r
  rw [hr] at h
  have a := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  have b := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  have c := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h
  have d := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
  simp [Entries.matrix, Entries.map, smul_eq_mul] at a b c d
  simp [eval_map, firstPolynomial, secondPolynomial, a, b, c, d]

private def DegreeBound (m : Entries ℤ[X]) (bound : ℕ) : Prop :=
  m.a.natDegree ≤ bound ∧ m.b.natDegree ≤ bound ∧
    m.c.natDegree ≤ bound ∧ m.d.natDegree ≤ bound

private theorem advance_degree (m : Entries ℤ[X]) (k bit : ℕ)
    (h : DegreeBound m k) : DegreeBound (advance X m bit) (k + 1) := by
  rcases h with ⟨ha, hb, hc, hd⟩
  have hweight : (weight (R := ℤ[X]) bit).natDegree ≤ 0 := by
    unfold weight
    split <;> simp
  have htop : ((2 : ℤ[X]) - weight bit * X).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (max_le (by simp)
      (natDegree_mul_le_of_le hweight (show (X : ℤ[X]).natDegree ≤ 1 by simp)))
  have hbottom : ((-2 : ℤ[X]) * X).natDegree ≤ 1 := by
    exact natDegree_mul_le_of_le (m := 0) (by simp) (show (X : ℤ[X]).natDegree ≤ 1 by simp)
  have htwo : (2 : ℤ[X]).natDegree ≤ 0 := by simp
  have first {p q : ℤ[X]} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
      (((2 : ℤ[X]) - weight bit * X) * p + weight bit * q).natDegree ≤ k + 1 :=
    natDegree_add_le_of_degree_le ((natDegree_mul_le_of_le htop hp).trans (by omega))
      ((natDegree_mul_le_of_le hweight hq).trans (by omega))
  have second {p q : ℤ[X]} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
      (((-2 : ℤ[X]) * X) * p + 2 * q).natDegree ≤ k + 1 :=
    natDegree_add_le_of_degree_le ((natDegree_mul_le_of_le hbottom hp).trans (by omega))
      ((natDegree_mul_le_of_le htwo hq).trans (by omega))
  exact ⟨first ha hc, first hb hd, second ha hc, second hb hd⟩

private theorem polynomial_degree (n : ℕ) : DegreeBound (polynomial n) n := by
  have fold (bits : List ℕ) (m : Entries ℤ[X]) (k : ℕ)
      (h : DegreeBound m k) : DegreeBound (bits.foldl (advance X) m) (k + bits.length) := by
    induction bits generalizing m k with
    | nil => simpa using h
    | cons bit bits ih =>
      simpa only [List.foldl_cons, List.length_cons, Nat.succ_add_eq_add_succ] using
        ih (advance X m bit) (k + 1) (advance_degree m k bit h)
  simpa [polynomial, run, word] using
    fold (word n) ⟨1, 0, 0, 1⟩ 0 (by simp [DegreeBound])

theorem pair_degree (n s t : ℕ) :
    (firstPolynomial n).natDegree ≤ n ∧ (secondPolynomial n s t).natDegree ≤ n := by
  obtain ⟨ha, hb, hc, hd⟩ := polynomial_degree n
  have sub {p : ℤ[X]} (hp : p.natDegree ≤ n) :
      (p - C ((2 : ℤ)^n)).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hp (by simp))
  have mul (s : ℤ) {p : ℤ[X]} (hp : p.natDegree ≤ n) :
      (C s * p).natDegree ≤ n := ((natDegree_C_mul_le s p).trans hp)
  exact ⟨sub ha, natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le hb (mul _ hc)) (mul _ (sub hd))⟩

end A401899TransferCertificate

open Polynomial
open A401899TransferCertificate

namespace A401899ModularCheck

section Coefficients

variable {R : Type*} [CommRing R]

noncomputable def encode : List R → R[X]
  | [] => 0
  | a :: p => C a + X * encode p

@[simp] theorem encode_nil : encode ([] : List R) = 0 := rfl

def add : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

@[simp] theorem encode_add (p q : List R) : encode (add p q) = encode p + encode q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp [add, encode, ih]; ring

def scale (a : R) (p : List R) : List R := p.map (a * ·)

@[simp] theorem encode_scale (a : R) (p : List R) :
    encode (scale a p) = C a * encode p := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    rw [show scale a (b :: p) = (a*b) :: scale a p from rfl]
    simp only [encode, ih, map_mul]
    ring

def shift : ℕ → List R → List R
  | 0, p => p
  | k + 1, p => 0 :: shift k p

@[simp] theorem encode_shift (k : ℕ) (p : List R) :
    encode (shift k p) = X^k * encode p := by
  induction k with
  | zero => simp [shift]
  | succ k ih => simp [shift, encode, ih, pow_succ]; ring

def trim [DecidableEq R] : List R → List R
  | [] => []
  | a :: p =>
    match trim p with
    | [] => if a = 0 then [] else [a]
    | b :: q => a :: b :: q

@[simp] theorem encode_trim [DecidableEq R] (p : List R) : encode (trim p) = encode p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [trim, encode]
    cases hp : trim p with
    | nil =>
      have hp0 : encode p = 0 := by simpa [hp] using ih.symm
      rw [hp0, mul_zero, add_zero]
      by_cases hz : a = 0 <;> simp [encode, hz]
    | cons b q => simp only [encode, ← ih, hp]

theorem encode_coeff (p : List R) (i : ℕ) :
    (encode p).coeff i = p.getD i 0 := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases i <;> simp [encode, coeff_add, coeff_X_mul, ih]

def divideAtOne : List R → List R
  | [] => []
  | [_] => []
  | _ :: a :: p => (a :: p).sum :: divideAtOne (a :: p)

theorem encode_divideAtOne (p : List R) :
    encode p = (X - 1) * encode (divideAtOne p) + C p.sum := by
  induction p with
  | nil => simp [divideAtOne]
  | cons a p ih =>
    cases p with
    | nil => simp [encode, divideAtOne]
    | cons b p =>
      rw [show encode (a :: b :: p) = C a + X * encode (b :: p) from rfl, ih]
      simp only [divideAtOne, encode, List.sum_cons, map_add]
      ring

def listAdvance (m : Entries (List R)) (bit : ℕ) : Entries (List R) :=
  let t : R := weight bit
  let top a c := add (scale 2 a) (add (shift 1 (scale (-t) a)) (scale t c))
  let bottom a c := add (shift 1 (scale (-2) a)) (scale 2 c)
  ⟨top m.a m.c, top m.b m.d, bottom m.a m.c, bottom m.b m.d⟩

private theorem encode_advance (m : Entries (List R)) (bit : ℕ) :
    (listAdvance m bit).map encode = advance (X : R[X]) (m.map encode) bit := by
  have hweight : C (weight (R := R) bit) = weight (R := R[X]) bit := by
    unfold weight
    split
    · exact C_ofNat 2
    · exact map_one C
  simp [listAdvance, Entries.map, advance, hweight, C_ofNat]
  exact ⟨by ring, by ring, by ring, by ring⟩

def listRun (bits : List ℕ) : Entries (List R) :=
  bits.foldl listAdvance ⟨[1], [], [], [1]⟩

theorem encode_run (bits : List ℕ) :
    (listRun (R := R) bits).map encode = run (X : R[X]) bits := by
  have fold (m : Entries (List R)) :
      (bits.foldl listAdvance m).map encode = bits.foldl (advance X) (m.map encode) := by
    induction bits generalizing m with
    | nil => rfl
    | cons bit bits ih => simp only [List.foldl_cons, ih, encode_advance]
  simpa [listRun, run, Entries.map, encode] using fold (⟨[1], [], [], [1]⟩ : Entries (List R))

def certificatePair (n s t : ℕ) : List R × List R :=
  let P : Entries (List R) := listRun (word n)
  let offset := [-(2 : R)^n]
  (add P.a offset, add (add P.b (scale (s : R) P.c)) (scale (t : R) (add P.d offset)))

theorem encode_pair (φ : ℤ →+* R) (n s t : ℕ) :
    encode (certificatePair (R := R) n s t).1 = (firstPolynomial n).map φ ∧
      encode (certificatePair (R := R) n s t).2 = (secondPolynomial n s t).map φ := by
  have hm : (polynomial n).map (mapRingHom φ) = run (X : R[X]) (word n) := by
    rw [polynomial, run_map, show (mapRingHom φ) X = X from map_X φ]
  have he := (encode_run (R := R) (word n)).trans hm.symm
  have a := congrArg Entries.a he
  have b := congrArg Entries.b he
  have c := congrArg Entries.c he
  have d := congrArg Entries.d he
  simp only [Entries.map, coe_mapRingHom] at a b c d
  simp [certificatePair, encode, firstPolynomial, secondPolynomial, a, b, c, d, sub_eq_add_neg,
    C_ofNat]

end Coefficients

section Coprimality

variable {K : Type*} [Field K] [DecidableEq K]

def euclideanCheck : ℕ → List K → List K → Bool
  | 0, _, _ => false
  | fuel + 1, p, q =>
    match q with
    | [] =>
      match p with
      | [a] => decide (a ≠ 0)
      | _ => false
    | _ :: _ =>
      if p.length < q.length then euclideanCheck fuel q p
      else
        let c := -(p.getLastD 0 / q.getLastD 0)
        let r := trim (add p (shift (p.length - q.length) (scale c q)))
        euclideanCheck fuel r q

theorem euclideanCheck_sound (fuel : ℕ) (p q : List K)
    (hc : euclideanCheck fuel p q = true) : IsCoprime (encode p) (encode q) := by
  induction fuel generalizing p q with
  | zero => simp [euclideanCheck] at hc
  | succ fuel ih =>
    cases q with
    | nil =>
      cases p with
      | nil => simp [euclideanCheck] at hc
      | cons a p =>
        cases p with
        | nil =>
          have ha : a ≠ 0 := by simpa [euclideanCheck] using hc
          exact ⟨C a⁻¹, 0, by simp [encode, ← map_mul, ha]⟩
        | cons b p => simp [euclideanCheck] at hc
    | cons b q =>
      simp only [euclideanCheck] at hc
      split at hc
      · exact (ih _ _ hc).symm
      · obtain ⟨u, v, he⟩ := ih _ _ hc
        simp only [encode_trim, encode_add, encode_shift, encode_scale] at he
        let c := - (p.getLastD 0 / (b :: q).getLastD 0)
        let h : K[X] := X ^ (p.length - (b :: q).length) * C c
        have eq : u * (encode p + h * encode (b :: q)) + v * encode (b :: q) = 1 := by
          simpa only [h, c, mul_assoc] using he
        refine ⟨u, v+u*h, ?_⟩
        linear_combination eq

end Coprimality

section Certificate

variable {K : Type*} [Field K] [DecidableEq K]

def accepted (n s t : ℕ) (strip : Bool) : Bool :=
  let pair : List K × List K := certificatePair n s t
  let a := trim (if strip then divideAtOne pair.1 else pair.1)
  let b := trim (if strip then divideAtOne pair.2 else pair.2)
  let degree := if strip then n - 1 else n
  decide (a.getD degree 0 ≠ 0 ∧ b.getD degree 0 ≠ 0) &&
    euclideanCheck (3*(n+1)) a b

end Certificate

end A401899ModularCheck

open Polynomial
open A401899TransferCertificate A401899ModularCheck

namespace A401899ProofAssembly

private noncomputable def stripPolynomial {R : Type*} [CommRing R]
    (strip : Bool) (f : R[X]) : R[X] :=
  if strip then f /ₘ (X - C 1) else f

private lemma encode_synthetic_division {R : Type*} [Field R] (p : List R) :
    encode (divideAtOne p) = (encode p) /ₘ (X - C 1) := by
  symm
  refine (div_modByMonic_unique _ (C p.sum) (monic_X_sub_C 1) ⟨?_, ?_⟩).1
  · simpa only [map_one, add_comm] using (encode_divideAtOne p).symm
  · rw [degree_X_sub_C]
    exact degree_C_le.trans_lt (by norm_num)

private theorem encode_normalized {K : Type*} [Field K] [DecidableEq K] (strip : Bool)
    (p : List K) :
    encode (trim (if strip then divideAtOne p else p)) = stripPolynomial strip (encode p) := by
  cases strip <;> simp [stripPolynomial, encode_synthetic_division]

private theorem map_strip {K : Type*} [Field K] {R : Type*} [CommRing R]
    (φ : R →+* K) (strip : Bool) (f : R[X]) :
    (stripPolynomial strip f).map φ = stripPolynomial strip (f.map φ) := by
  cases strip
  · rfl
  · change (f /ₘ (X - C (1 : R))).map φ = f.map φ /ₘ (X - C (1 : K))
    rw [map_divByMonic φ (monic_X_sub_C (1 : R)), Polynomial.map_sub, map_X, map_C, map_one]

private theorem strip_degree (f : ℤ[X]) (n : ℕ) (h : f.natDegree ≤ n) (strip : Bool) :
    (stripPolynomial strip f).natDegree ≤ (if strip then n - 1 else n) := by
  cases strip
  · exact h
  · change (f /ₘ (X - C (1 : ℤ))).natDegree ≤ n - 1
    rw [natDegree_divByMonic f (monic_X_sub_C (1 : ℤ)), natDegree_X_sub_C]
    exact Nat.sub_le_sub_right h 1

theorem verified_polynomials {K : Type*} [Field K] [DecidableEq K] (n s t : ℕ)
    (hn : 3 ≤ n) (strip : Bool) (hcheck : accepted (K := K) n s t strip = true) (r : ℝ) :
    ¬ (((stripPolynomial strip (firstPolynomial n)).map (Int.castRingHom ℝ)).eval r = 0 ∧
      ((stripPolynomial strip (secondPolynomial n s t)).map (Int.castRingHom ℝ)).eval r = 0) := by
  let φ := Int.castRingHom K
  let pair : List K × List K := certificatePair n s t
  let a := trim (if strip then divideAtOne pair.1 else pair.1)
  let b := trim (if strip then divideAtOne pair.2 else pair.2)
  let degree := if strip then n - 1 else n
  let f := stripPolynomial strip (firstPolynomial n)
  let g := stripPolynomial strip (secondPolynomial n s t)
  change ¬ ((f.map _).eval r = 0 ∧ (g.map _).eval r = 0)
  change (decide (a.getD degree 0 ≠ 0 ∧ b.getD degree 0 ≠ 0) &&
    euclideanCheck (3*(n+1)) a b) = true at hcheck
  obtain ⟨hcoeff, hcoprime⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoeff' := of_decide_eq_true hcoeff
  have ha : encode a = f.map φ := by
    rw [encode_normalized, (encode_pair φ n s t).1, ← map_strip]
  have hb : encode b = g.map φ := by
    rw [encode_normalized, (encode_pair φ n s t).2, ← map_strip]
  have lower (p : List K) (h : p.getD degree 0 ≠ 0) : degree ≤ (encode p).natDegree :=
    le_natDegree_of_ne_zero (by rwa [encode_coeff])
  have hdF := lower a hcoeff'.1
  have hdG := lower b hcoeff'.2
  rw [ha] at hdF
  rw [hb] at hdG
  have hdpos : 0 < degree := by cases strip <;> simp [degree] <;> omega
  have hf : f ≠ 0 := by
    intro hf
    simp [hf] at hdF
    omega
  refine no_common_real_root φ f g hf ?_ ?_ ?_ r
  · exact le_antisymm natDegree_map_le ((strip_degree _ _ (pair_degree n s t).1 strip).trans hdF)
  · exact le_antisymm natDegree_map_le ((strip_degree _ _ (pair_degree n s t).2 strip).trans hdG)
  · simpa only [ha, hb] using euclideanCheck_sound _ _ _ hcoprime

private theorem real_root_of_stripped {f : ℤ[X]} {r : ℝ}
    (h1 : (f.map (Int.castRingHom ℝ)).eval 1 = 0) (hr : (f.map (Int.castRingHom ℝ)).eval r = 0)
    (hne : r ≠ 1) :
    ((stripPolynomial true f).map (Int.castRingHom ℝ)).eval r = 0 := by
  let φ := Int.castRingHom ℝ
  let g := f.map φ
  have hd : X - C (1 : ℝ) ∣ g := dvd_iff_isRoot.mpr h1
  have hm : g %ₘ (X - C 1) = 0 := (modByMonic_eq_zero_iff_dvd (monic_X_sub_C 1)).mpr hd
  have hp : (X - C 1) * (g /ₘ (X - C 1)) = g := by
    let G : ℝ[X] := X - C 1
    change G * (g /ₘ G) = g
    have h := modByMonic_add_div g G
    change g %ₘ G = 0 at hm
    rw [hm, zero_add] at h
    exact h
  have h := congrArg (eval r) hp
  change (g.eval r) = 0 at hr
  simp only [eval_mul, eval_sub, eval_X, eval_C, hr] at h
  rw [map_strip φ]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

def singleton (n : ℕ) : Bool := decide (n ∈ [33,53,106])

theorem transfer_case {K : Type*} [Field K] [DecidableEq K] (n s t : ℕ)
    (hn : 3 ≤ n) (hbound : n ≤ 400)
    (hcheck : accepted (K := K) n s t (singleton n) = true) :
    {r : ℝ | transfer n r = 1} = if n ∈ [33,53,106] then {1} else ∅ := by
  by_cases hex : n ∈ [33,53,106]
  · have hs : singleton n = true := by simp [singleton, hex]
    rw [hs] at hcheck
    rw [if_pos hex]
    ext r
    change transfer n r = 1 ↔ r = 1
    constructor
    · intro hr
      by_contra hne
      obtain ⟨hf, hg⟩ := identity_implies_common_root n s t hbound r hr
      obtain ⟨hf1, hg1⟩ := identity_implies_common_root n s t hbound 1 (singleton_witness n hex)
      exact verified_polynomials n s t hn true hcheck r
        ⟨real_root_of_stripped hf1 hf hne, real_root_of_stripped hg1 hg hne⟩
    · rintro rfl
      exact singleton_witness n hex
  · have hs : singleton n = false := by simp [singleton, hex]
    rw [hs] at hcheck
    rw [if_neg hex]
    ext r
    change transfer n r = 1 ↔ False
    exact ⟨fun hr => verified_polynomials n s t hn false hcheck r
      (identity_implies_common_root n s t hbound r hr), False.elim⟩

end A401899ProofAssembly

open A401899TransferCertificate

namespace A401899PackedCheck

def fixedPrefix (n : ℕ) := (OMA.S_oeis_a401899.fibStr 13).take n

set_option maxRecDepth 4096 in
theorem fixedPrefix_eq (n : ℕ) (hn : n ≤ 400) : fixedPrefix n = word n := by
  let w := OMA.S_oeis_a401899.fibStr 13
  have hlen : n ≤ w.length := hn.trans (by decide)
  apply List.ext_getElem
  · simp [fixedPrefix, word, show n ≤ (OMA.S_oeis_a401899.fibStr 13).length from hlen]
  · intro i hi hj
    have hin : i < n := by simpa [word] using hj
    have hiw := hin.trans_le hlen
    calc
      (fixedPrefix n)[i] = w[i] := (List.getElem_take' hiw hin).symm
      _ = (word n)[i] := by
        simp [word, w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]

end A401899PackedCheck

open A401899TransferCertificate A401899ProofAssembly

namespace A401899FiniteTable

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem singleton_cases (n : ℕ) (hn : n ∈ [33,53,106]) :
    {r : ℝ | transfer n r = 1} = ({1} : Set ℝ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · simpa using transfer_case (K := ZMod 5) 33 1 0 (by decide) (by decide) (by decide +kernel)
  · simpa using transfer_case (K := ZMod 3) 53 1 1 (by decide) (by decide) (by decide +kernel)
  · simpa using transfer_case (K := ZMod 5) 106 1 0 (by decide) (by decide) (by decide +kernel)

end A401899FiniteTable

open Polynomial

namespace A401899RadixCheck

theorem term_le_eval (f : ℕ[X]) (b i : ℕ) : f.coeff i * b^i ≤ f.eval b := by
  by_cases hi : f.coeff i = 0
  · simp [hi]
  · rw [eval_eq_sum]
    exact Finset.single_le_sum (f := fun j => f.coeff j * b^j)
      (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr hi)

theorem coeff_le_eval_one (f : ℕ[X]) (i : ℕ) : f.coeff i ≤ f.eval 1 := by
  simpa using term_le_eval f 1 i

theorem div_mod_eval (f : ℕ[X]) (b : ℕ) (hb : 0 < b) (hc : f.coeff 0 < b) :
    f.eval b / b = f.divX.eval b ∧ f.eval b % b = f.coeff 0 := by
  have he : b * f.divX.eval b + f.coeff 0 = f.eval b := by
    simpa using congrArg (eval b) (X_mul_divX_add f)
  rw [← he]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hc, zero_add]
  · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hc]

theorem digit_of_eval (f : ℕ[X]) (b i : ℕ) (hb : 0 < b)
    (hc : ∀ j, f.coeff j < b) : f.eval b / b^i % b = f.coeff i := by
  induction i generalizing f with
  | zero => simpa using (div_mod_eval f b hb (hc 0)).2
  | succ i ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, (div_mod_eval f b hb (hc 0)).1, ← coeff_divX]
    exact ih f.divX (fun j => by rw [coeff_divX]; exact hc _)

theorem degree_of_eval_lt (f : ℕ[X]) (b n : ℕ) (hb : 0 < b)
    (hlt : f.eval b < b^(n+1)) : f.natDegree ≤ n := by
  by_contra hn
  have hdeg : n + 1 ≤ f.natDegree := by omega
  have hnonzero : f ≠ 0 := by intro h; simp [h] at hdeg
  have hc : 1 ≤ f.coeff f.natDegree := Nat.one_le_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr hnonzero)
  have hprod : b^f.natDegree ≤ f.coeff f.natDegree * b^f.natDegree := by
    simpa using Nat.mul_le_mul_right (b^f.natDegree) hc
  exact hlt.not_ge ((Nat.pow_le_pow_right hb hdeg).trans
    (hprod.trans (term_le_eval f b f.natDegree)))

private theorem zero_of_eval_zero (f : ℕ[X]) (b : ℕ) (hb : 0 < b)
    (hz : f.eval b = 0) : f = 0 := by
  ext i
  have h := term_le_eval f b i
  rw [hz] at h
  simp only [coeff_zero]
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h)).resolve_right (pow_ne_zero _ (Nat.ne_of_gt hb))

def residueTail (base p : ℕ) : ℕ → ℕ → Bool
  | 0, z => z == 0
  | k + 1, z => (z % base % p == 0) && residueTail base p k (z / base)

def residueOne (base p fuel z : ℕ) : Bool :=
  (z % base % p == 1) && residueTail base p fuel (z / base)

private theorem cast_of_mod_zero {n p : ℕ} (h : n % p = 0) : (n : ZMod p) = 0 :=
  ZMod.natCast_eq_zero_iff n p |>.mpr (Nat.dvd_of_mod_eq_zero h)

theorem residueTail_sound {base p : ℕ} (fuel : ℕ) (f : ℕ[X]) (hb : 0 < base)
    (hc : ∀ i, f.coeff i < base) (h : residueTail base p fuel (f.eval base) = true) :
    f.map (Nat.castRingHom (ZMod p)) = 0 := by
  let φ := Nat.castRingHom (ZMod p)
  induction fuel generalizing f with
  | zero =>
    have hz : f.eval base = 0 := beq_iff_eq.mp h
    rw [zero_of_eval_zero f base hb hz, Polynomial.map_zero]
  | succ fuel ih =>
    simp only [residueTail, Bool.and_eq_true, beq_iff_eq] at h
    have hradix := div_mod_eval f base hb (hc 0)
    have hconstant : φ (f.coeff 0) = 0 :=
      cast_of_mod_zero (hradix.2 ▸ h.1)
    have htail := ih f.divX (fun i => by rw [coeff_divX]; exact hc _) (hradix.1 ▸ h.2)
    change f.divX.map φ = 0 at htail
    have he := congrArg (map φ) (X_mul_divX_add f)
    rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, htail, hconstant] at he
    simpa using he.symm

theorem residueOne_sound {base p : ℕ} (fuel : ℕ) (f : ℕ[X]) (hb : 0 < base)
    (hp : 1 < p) (hc : ∀ i, f.coeff i < base)
    (h : residueOne base p fuel (f.eval base) = true) :
    f.map (Nat.castRingHom (ZMod p)) = 1 := by
  let φ := Nat.castRingHom (ZMod p)
  simp only [residueOne, Bool.and_eq_true, beq_iff_eq] at h
  have hradix := div_mod_eval f base hb (hc 0)
  have hconstant : φ (f.coeff 0) = 1 := by
    have hc' := (ZMod.natCast_eq_natCast_iff' (f.coeff 0) 1 p).mpr
      (by rw [Nat.mod_eq_of_lt hp]; exact hradix.2 ▸ h.1)
    simpa [φ] using hc'
  have htail := residueTail_sound fuel f.divX hb (fun i => by rw [coeff_divX]; exact hc _)
    (hradix.1 ▸ h.2)
  change f.divX.map φ = 0 at htail
  have he := congrArg (map φ) (X_mul_divX_add f)
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, htail, hconstant] at he
  simpa using he.symm

noncomputable def fromDigits : List ℕ → ℕ[X]
  | [] => 0
  | a :: as => C a + X * fromDigits as

theorem eval_fromDigits (b : ℕ) (a : List ℕ) :
    (fromDigits a).eval b = Nat.ofDigits b a := by
  induction a with
  | nil => simp [fromDigits, Nat.ofDigits]
  | cons a l ih => simp [fromDigits, Nat.ofDigits, ih]

theorem eval_one_fromDigits (a : List ℕ) : (fromDigits a).eval 1 = a.sum := by
  rw [eval_fromDigits, Nat.ofDigits_one]

end A401899RadixCheck

open Polynomial A401899TransferCertificate A401899PackedCheck A401899RadixCheck

namespace A401899PositiveTransfer

def positiveAdvance {R : Type*} [Semiring R] (x : R) (m : Entries R) (bit : ℕ) : Entries R :=
  let t : R := weight bit
  ⟨(2+t*x)*m.a+t*m.c, (2+t*x)*m.b+t*m.d, 2*x*m.a+2*m.c, 2*x*m.b+2*m.d⟩

def positiveRun {R : Type*} [Semiring R] (x : R) (bits : List ℕ) : Entries R :=
  bits.foldl (positiveAdvance x) ⟨1,0,0,1⟩

private theorem positiveAdvance_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : R) (e : Entries R) (bit : ℕ) :
    (positiveAdvance x e bit).map f = positiveAdvance (f x) (e.map f) bit := by
  have htwo : f (2 : R) = 2 := by simpa only [Nat.cast_ofNat] using map_natCast f 2
  by_cases h : bit = 0 <;> simp [positiveAdvance, Entries.map, weight, h, htwo]

theorem positiveRun_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : R) (bits : List ℕ) :
    (positiveRun x bits).map f = positiveRun (f x) bits := by
  have fold (m : Entries R) :
      (bits.foldl (positiveAdvance x) m).map f =
        bits.foldl (positiveAdvance (f x)) (m.map f) := by
    induction bits generalizing m with
    | nil => rfl
    | cons bit bits ih => simp only [List.foldl_cons, ih, positiveAdvance_map]
  simpa [positiveRun, Entries.map] using fold (⟨1,0,0,1⟩ : Entries R)

private theorem positiveRun_neg {R : Type*} [CommRing R] (x : R) (bits : List ℕ) :
    positiveRun (-x) bits = run x bits := by
  have step (m : Entries R) (bit : ℕ) : positiveAdvance (-x) m bit = advance x m bit := by
    simp [positiveAdvance, advance, sub_eq_add_neg, mul_neg]
  unfold positiveRun run
  congr 1
  funext m bit
  exact step m bit

private theorem positiveRun_zero (bits : List ℕ) :
    (positiveRun (0 : ℕ) bits).a = 2^bits.length ∧
    (positiveRun (0 : ℕ) bits).d = 2^bits.length := by
  have fold (m : Entries ℕ) (hz : m.c = 0) :
      (bits.foldl (positiveAdvance 0) m).a = 2^bits.length * m.a ∧
      (bits.foldl (positiveAdvance 0) m).d = 2^bits.length * m.d := by
    induction bits generalizing m with
    | nil => simp
    | cons bit bits ih =>
      have h := ih (positiveAdvance 0 m bit) (by simp [positiveAdvance, hz])
      simpa [positiveAdvance, hz, List.foldl_cons, pow_succ, mul_assoc] using h
  simpa [positiveRun] using fold (⟨1,0,0,1⟩ : Entries ℕ) rfl

noncomputable def naturalMatrix (n : ℕ) : Entries ℕ[X] := positiveRun X (fixedPrefix n)

noncomputable def naturalFirst (n : ℕ) : ℕ[X] := (naturalMatrix n).a.erase 0

noncomputable def naturalSecond (n s t : ℕ) : ℕ[X] :=
  (naturalMatrix n).b + C s * (naturalMatrix n).c + C t * (naturalMatrix n).d.erase 0

private theorem naturalMatrix_eval (n b : ℕ) :
    (naturalMatrix n).map (evalRingHom b) = positiveRun b (fixedPrefix n) := by
  rw [naturalMatrix, positiveRun_map, show evalRingHom b X = b from eval_X]

private theorem diagonal_constants (n : ℕ) (hn : n ≤ 400) :
    (naturalMatrix n).a.coeff 0 = 2^n ∧ (naturalMatrix n).d.coeff 0 = 2^n := by
  have h := naturalMatrix_eval n 0
  have hz := positiveRun_zero (fixedPrefix n)
  have ha := congrArg Entries.a h
  have hd := congrArg Entries.d h
  have hlen : (fixedPrefix n).length = n := by
    simp [fixedPrefix_eq n hn, word]
  rw [hlen] at hz
  simp [Entries.map] at ha hd
  simpa only [coeff_zero_eq_eval_zero] using And.intro (ha.trans hz.1) (hd.trans hz.2)

def values (n s t b : ℕ) : ℕ × ℕ :=
  let m : Entries ℕ := positiveRun b (fixedPrefix n)
  (m.a-2^n, m.b+s*m.c+t*(m.d-2^n))

theorem values_spec (n s t b : ℕ) (hn : n ≤ 400) :
    (naturalFirst n).eval b = (values n s t b).1 ∧
    (naturalSecond n s t).eval b = (values n s t b).2 := by
  have erase (q : ℕ[X]) : (q.erase 0).eval b = q.eval b - q.coeff 0 := by
    have h := congrArg (eval b) (monomial_add_erase q 0)
    simp at h
    omega
  have h := naturalMatrix_eval n b
  have ha := congrArg Entries.a h
  have hb := congrArg Entries.b h
  have hc := congrArg Entries.c h
  have hd := congrArg Entries.d h
  simp [Entries.map] at ha hb hc hd
  obtain ⟨ha0, hd0⟩ := diagonal_constants n hn
  simp [naturalFirst, naturalSecond, values, erase, ha0, hd0, ha, hb, hc, hd]

private theorem negative_real_values (n s t : ℕ) (hn : n ≤ 400) (r : ℝ)
    (hr : transfer n r = 1) :
    (naturalFirst n).eval₂ (Nat.castRingHom ℝ) (-r) = 0 ∧
    (naturalSecond n s t).eval₂ (Nat.castRingHom ℝ) (-r) = 0 := by
  let f := eval₂RingHom (Nat.castRingHom ℝ) (-r)
  have h : ((naturalMatrix n).map f).matrix = (2 : ℝ)^n • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [naturalMatrix, positiveRun_map, show f X = -r from eval₂_X _ _,
      positiveRun_neg, fixedPrefix_eq n hn, run_real_transfer n hn r, hr]
  have a := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 0) h
  have b := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 1) h
  have c := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 1 0) h
  have d := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 1 1) h
  simp [Entries.matrix, Entries.map, smul_eq_mul, f] at a b c d
  have erase (q : ℕ[X]) :
      (q.erase 0).eval₂ (Nat.castRingHom ℝ) (-r) =
        q.eval₂ (Nat.castRingHom ℝ) (-r) - (q.coeff 0 : ℝ) := by
    have e := congrArg (eval₂ (Nat.castRingHom ℝ) (-r)) (monomial_add_erase q 0)
    simp at e
    linarith
  obtain ⟨ha0,hd0⟩ := diagonal_constants n hn
  simp [naturalFirst, naturalSecond, erase, a, b, c, d, ha0, hd0]

private theorem map_nat_int {R : Type*} [Ring R] (q : ℕ[X]) :
    (q.map (Nat.castRingHom ℤ)).map (Int.castRingHom R) = q.map (Nat.castRingHom R) := by
  rw [Polynomial.map_map]
  congr 1
  ext n
  simp

def radixCertificate (p n s t u v : ℕ) : Bool :=
  let a := Nat.digits 32 u
  let d := Nat.digits 32 v
  let base := 2^(4*n+20)
  let h := values n s t 1
  let e := values n s t base
  let topF := e.1 / base^n
  let topG := e.2 / base^n
  let z := Nat.ofDigits base a * e.1 + Nat.ofDigits base d * e.2
  decide (h.1 < base ∧ h.2 < base ∧ a.sum*h.1+d.sum*h.2 < base) &&
    decide (topF < base ∧ topG < base ∧ topF % p ≠ 0 ∧ topG % p ≠ 0) &&
    residueOne base p (2*n+1) z

theorem radixCertificate_sound (p n s t u v : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (hbound : n ≤ 400)
    (h : radixCertificate p n s t u v = true) :
    {r : ℝ | transfer n r = 1} = ∅ := by
  let f := naturalFirst n
  let g := naturalSecond n s t
  let a := Nat.digits 32 u
  let d := Nat.digits 32 v
  let A := fromDigits a
  let D := fromDigits d
  let b : ℕ := 2^(4*n+20)
  let F := f.map (Nat.castRingHom ℤ)
  let G := g.map (Nat.castRingHom ℤ)
  let φ := Int.castRingHom (ZMod p)
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hb : 0 < b := by positivity
  have e1 : f.eval 1 = (values n s t 1).1 := (values_spec n s t 1 hbound).1
  have e2 : g.eval 1 = (values n s t 1).2 := (values_spec n s t 1 hbound).2
  have eb1 : f.eval b = (values n s t b).1 := (values_spec n s t b hbound).1
  have eb2 : g.eval b = (values n s t b).2 := (values_spec n s t b hbound).2
  change (decide ((values n s t 1).1 < b ∧ (values n s t 1).2 < b ∧
      a.sum*(values n s t 1).1+d.sum*(values n s t 1).2 < b) &&
    decide ((values n s t b).1 / b^n < b ∧ (values n s t b).2 / b^n < b ∧
      ((values n s t b).1 / b^n) % p ≠ 0 ∧ ((values n s t b).2 / b^n) % p ≠ 0) &&
    residueOne b p (2*n+1)
      (Nat.ofDigits b a * (values n s t b).1 + Nat.ofDigits b d * (values n s t b).2)) = true at h
  simp only [Bool.and_eq_true, ← e1, ← e2, ← eb1, ← eb2] at h
  obtain ⟨⟨mass, leading⟩, hbez⟩ := h
  obtain ⟨massF, massG, massSum⟩ := of_decide_eq_true mass
  obtain ⟨topF, topG, nonzeroF, nonzeroG⟩ := of_decide_eq_true leading
  have count (q : ℕ[X]) (hq : q.eval b / b^n < b) : q.natDegree ≤ n :=
    degree_of_eval_lt q b n hb (by
      rw [pow_succ', ← Nat.div_lt_iff_lt_mul (pow_pos hb n)]
      exact hq)
  have degF := count f topF
  have degG := count g topG
  have red (q : ℕ[X]) (hmass : q.eval 1 < b) (hc : q.eval b / b^n < b)
      (hnz : (q.eval b / b^n) % p ≠ 0) :
      ((q.map (Nat.castRingHom ℤ)).map φ).coeff n ≠ 0 := by
    rw [map_nat_int, coeff_map]
    have eq := digit_of_eval q b n hb (fun i => (coeff_le_eval_one q i).trans_lt hmass)
    rw [Nat.mod_eq_of_lt hc] at eq
    change (q.coeff n : ZMod p) ≠ 0
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff _ p).mp hz
    apply hnz
    rw [eq]
    exact Nat.mod_eq_zero_of_dvd hh
  have lF : n ≤ (F.map φ).natDegree := le_natDegree_of_ne_zero (red f massF topF nonzeroF)
  have lG : n ≤ (G.map φ).natDegree := le_natDegree_of_ne_zero (red g massG topG nonzeroG)
  have F0 : F ≠ 0 := by intro e; simp [e] at lF; omega
  have nF : (F.map φ).natDegree = F.natDegree :=
    le_antisymm natDegree_map_le ((natDegree_map_le.trans degF).trans lF)
  have nG : (G.map φ).natDegree = G.natDegree :=
    le_antisymm natDegree_map_le ((natDegree_map_le.trans degG).trans lG)
  have hh : (A*f + D*g).eval 1 < b := by
    simpa [A, D, eval_one_fromDigits] using massSum
  have he : residueOne b p (2*n+1) ((A*f+D*g).eval b) = true := by
    simpa [A, D, eval_fromDigits] using hbez
  have eq := residueOne_sound (2*n+1) (A*f+D*g) hb hp
    (fun i => (coeff_le_eval_one _ i).trans_lt hh) he
  have cop : IsCoprime (F.map φ) (G.map φ) := by
    refine ⟨A.map (Nat.castRingHom (ZMod p)), D.map (Nat.castRingHom (ZMod p)), ?_⟩
    simpa [F, G, φ, map_nat_int, Polynomial.map_add, Polynomial.map_mul] using eq
  ext r
  change transfer n r = 1 ↔ False
  refine ⟨fun hr => no_common_real_root φ F G F0 nF nG cop (-r) ?_, False.elim⟩
  simpa [F, G, map_nat_int, eval_map] using negative_real_values n s t hbound r hr

end A401899PositiveTransfer

open A401899TransferCertificate A401899PositiveTransfer A401899FiniteTable

namespace A401899RadixAssembly

structure Certificate where
  length : ℕ
  prime : ℕ
  offDiagonal : ℕ
  diagonal : ℕ
  leftMultiplier : ℕ
  rightMultiplier : ℕ

def Certificate.verified (c : Certificate) : Bool :=
  decide (3 ≤ c.length ∧ c.length ≤ 400 ∧ c.prime.Prime) &&
    radixCertificate c.prime c.length c.offDiagonal c.diagonal c.leftMultiplier c.rightMultiplier

theorem Certificate.classifies (c : Certificate) (h : c.verified = true) :
    {r : ℝ | transfer c.length r = 1} = ∅ := by
  simp only [Certificate.verified, Bool.and_eq_true] at h
  obtain ⟨lo, hi, hp⟩ := of_decide_eq_true h.1
  letI : Fact c.prime.Prime := ⟨hp⟩
  exact radixCertificate_sound c.prime c.length c.offDiagonal c.diagonal c.leftMultiplier
    c.rightMultiplier lo hi h.2

def ordinaryLengths : List ℕ :=
  (List.range 401).filter (fun n => decide (3 ≤ n ∧ n ∉ [12,20,32,52,84,136,220,356] ∧
    n ∉ [33,53,106]))

end A401899RadixAssembly

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch003_019 : List Certificate := [
  ⟨3, 3, 1, 0,
    1024,
    2050⟩,
  ⟨4, 3, 1, 0,
    1026,
    2050⟩,
  ⟨5, 3, 1, 0,
    2132032,
    2129922⟩,
  ⟨6, 3, 1, 0,
    33589280,
    67143682⟩,
  ⟨7, 3, 1, 0,
    1140918306,
    1142982658⟩,
  ⟨8, 3, 1, 0,
    36540777506,
    69828871202⟩,
  ⟨9, 7, 1, 0,
    34359742533,
    206196211810⟩,
  ⟨10, 3, 1, 0,
    70438572032002,
    70368812402690⟩,
  ⟨11, 5, 1, 0,
    2289183279349761,
    3520640561809507⟩,
  ⟨13, 5, 1, 0,
    3605134871145611361,
    1229624639460869217⟩,
  ⟨14, 3, 1, 0,
    39201618141960471617,
    75011957592574462017⟩,
  ⟨15, 5, 1, 1,
    1180627756274533009444,
    2401679645568058656769⟩,
  ⟨16, 3, 1, 1,
    76813433561311931795489,
    38960678657014429157377⟩,
  ⟨17, 3, 1, 0,
    2455669808705105029007425,
    1286847245681084681159713⟩,
  ⟨18, 3, 1, 0,
    1247923389579426212642816,
    1246742833916070850462753⟩,
  ⟨19, 3, 1, 0,
    1317729219473961373199762464,
    2514643661894130054325143553⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch003_019_checked : radixbatch003_019.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch021_038 : List Certificate := [
  ⟨21, 3, 1, 1,
    81781491765528641315438330914,
    39653977026666847408622700545⟩,
  ⟨22, 5, 1, 0,
    3921834054745349635271326566468,
    2618364076888102557428413890595⟩,
  ⟨23, 3, 1, 0,
    81169252495900780572580817963009,
    81211419867450730976028991193121⟩,
  ⟨24, 5, 1, 0,
    128511963018574727631857304618437761,
    85714889213005674072751676202189955⟩,
  ⟨25, 3, 1, 0,
    1373365054422386988038744785001940001,
    2744172071600041484559105230490372098⟩,
  ⟨26, 5, 1, 0,
    170146538176338868766268062472388872228,
    130430623935753445021645175728515318884⟩,
  ⟨27, 3, 1, 0,
    83078096692729052866943271198328897,
    41580289080854511848459009297253410⟩,
  ⟨28, 7, 1, 0,
    175591103916093142463026326203600708206595,
    217952232214920185873376170195649600554117⟩,
  ⟨29, 3, 1, 0,
    2787679592514375080234927771809646311900225,
    1395157704417760714692460504693892786948162⟩,
  ⟨30, 3, 1, 1,
    47432724763073167949762337666620794165299200,
    92080409818074511293270343788664138818947138⟩,
  ⟨31, 3, 1, 0,
    2855934141797153545654079833947985452931809346,
    2857282979933883011435410784320652697898386498⟩,
  ⟨34, 3, 1, 0,
    48276697895830718901866308562700116112353683081250,
    48231027364819132527896192152041402588174370242626⟩,
  ⟨35, 5, 1, 0,
    4495716236194949598467968076254620202647432641646688,
    2996263947641955338387120314567019331149797633654818⟩,
  ⟨36, 3, 1, 0,
    1544810174400730681231251694183285762350825285421122,
    1543345729022881096623966456369469291933172636845090⟩,
  ⟨37, 7, 1, 0,
    7951325969433133209063252445577077502603483788428351590,
    3116164101534664025749157879676993792626952203760932994⟩,
  ⟨38, 3, 1, 0,
    3115874771354195959445144820217689978271624470298887170,
    1628323325941719559739650185224594626857002919466633281⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch021_038_checked : radixbatch021_038.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch039_056 : List Certificate := [
  ⟨39, 5, 1, 1,
    3287252420192832232147272082972446780841744781503865327746,
    6425806281040097141917690086921071066927484618506015604867⟩,
  ⟨40, 3, 1, 0,
    100482717107019893350096644816782396973336118683207817234465,
    50219974655149381191893634202654487292459995217110810820609⟩,
  ⟨41, 5, 1, 0,
    1760877412953616961819628742318644672450461308855071065311268,
    3421170780198021769651943223640510407521078066579459000075329⟩,
  ⟨42, 3, 1, 0,
    1707371723005324381753868453943333101354656742760475873280065,
    3267331067070498994003899905157176449155764690197228803883009⟩,
  ⟨43, 3, 1, 0,
    1648770221079523449877051609934900171395739467766336690267949056,
    3294323473447942085720696783502088960135965175666742238231200833⟩,
  ⟨44, 3, 1, 0,
    3345648198900211434010737565253961507299036885199126935335110656,
    3342483019343606097072362484582072972496296725070975634780521473⟩,
  ⟨45, 3, 1, 0,
    3475308842080188863568307432089487674018047634197027344285045917760,
    1739299974344568517981108134822550440396149939571633245659468955713⟩,
  ⟨46, 7, 1, 0,
    224163801516881600096409217253807664119847604692192126861129853113409,
    165292790561843383659296348590979586988439354540971198370750517022851⟩,
  ⟨47, 3, 1, 0,
    1835017320455122423668866795426616659722997676848619841283185836032065,
    1833276428105758325161956547836227225245348963001432545263444152026177⟩,
  ⟨48, 5, 1, 1,
    62338299796579176082884592607240197718783162608215218293439000240750692,
    224525967154662030249137490435920240656185133348744385141941691448690692⟩,
  ⟨49, 3, 1, 0,
    110537571747170292478894590326953874789511912757963436335431876193878049,
    110428050203422139173434278439792646501830663861635655176771949016711169⟩,
  ⟨50, 5, 1, 0,
    173156245949574036189908298397966431025396625188529479084844836869992645635,
    118439202653165482196562620135566511392208317276481201469067212373440434307⟩,
  ⟨51, 3, 1, 0,
    3678687742250125476056969691895980855568486147054823525405566407669889106944,
    1922443539215144744356025301995126318262984425483750601019333560353441185826⟩,
  ⟨54, 5, 1, 0,
    244558433415492667469172889273189302920069735528480810313546690045011062381707329,
    177918276809748195263176006762063184191172413759105993511312915590959612100186180⟩,
  ⟨55, 3, 1, 0,
    120481727214427940527330422145394567440271051604646452601770838718136144923526177,
    62992709330299684412888833935790490806986525037162146128752531783011823213674530⟩,
  ⟨56, 3, 1, 0,
    61140147213756498138507057286387522014174580016984320603946448202119169910540321,
    122334345871637559228147789723423945053550714390268206713816539353088481256571970⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch039_056_checked : radixbatch039_056.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch057_072 : List Certificate := [
  ⟨57, 5, 1, 0,
    2125033157431996380400888096647176645022806767802209312697807151099444897240189109250,
    4128408659398443146075924073684010676582770059130780464657978094610956242545825352707⟩,
  ⟨58, 3, 1, 0,
    2067881887471020658597720574933159198122578311576617792915586744075458427472317514816,
    3946166726900175124134264636937147449310380285463447547810851537423586105691575713858⟩,
  ⟨59, 5, 1, 0,
    4172980066697502487732757690343224715577327767515380031601047274400422236900548046524545,
    6098043522083640698055023330749142725967167916823275219272761691270731805404121484363812⟩,
  ⟨60, 3, 1, 0,
    127318633919887873453710794187922570620507393752466840401261981667506384865032965419171905,
    127378856655488921949556829498222301593757958158538270681129954155416563575590008118118402⟩,
  ⟨61, 5, 1, 0,
    6310103274313652933413467436545798868762657592500298700538437997180521844870983763738267777,
    4205493505132650740435531283514390806458637534024730020892749303646954518756980824390795300⟩,
  ⟨62, 3, 1, 0,
    2104675821883348645483419639101276931820512347103109266521620929219376297120773554514757634,
    2102686652253503713615832769215140537736501785409374366477246186115085689312593615447392322⟩,
  ⟨63, 5, 1, 0,
    8545628511523964791978645340809670049760712909318792157728661446163778361908148495587068708963,
    2216488298124436346993723069252655925009785574567526074511277769247125878000087802803557371970⟩,
  ⟨64, 3, 1, 0,
    66884041302433581125319108495271087575197490540315249806813063115541918768808413139388233451584,
    133631662854516757365278512973136637621563135102041041567096295742384555716134813140560938795009⟩,
  ⟨65, 11, 1, 0,
    10690383455738954988917695824278588557576155152218321846292839340544176923860375750182542567938081,
    7090527568163303701700004802326882467480899486910684205335035135096547684595528665199072453434439⟩,
  ⟨66, 3, 1, 0,
    70623222487181565822116143635775964487931401433591154010845716160224302495945078073737736758559745,
    140979316224438245183828499856304574198285758140058417943953915322866419143112450619066337032437761⟩,
  ⟨67, 3, 1, 0,
    4442855187991826005632693296724172881119377121572975568206591368431581834414728678882103897277663266,
    2328292686034573342997726832984104798976874654107224073593509518110311749593614962700033716546242593⟩,
  ⟨68, 3, 1, 0,
    144358685637154160876319052125918768986148504643139836618822777060913517043913607543281467425832306753,
    144426968258516301622263893838204207498547877281244457492218501219420336726080834812656126424762091553⟩,
  ⟨69, 3, 1, 0,
    2239815296503724193683164761517172582062607407856868532734481628089607146281131643224124935914235397154,
    4483866192715821322186326291262600611101194504297397504942057692746099131143137312092324176450055899137⟩,
  ⟨70, 3, 1, 0,
    4553924494086646166141259014612019566525933801797863798117572016649908049457368818538395399815459538976,
    4549620480274576071187080416975706130438178520620866495511061515476810491800197480060175733385261482017⟩,
  ⟨71, 3, 1, 0,
    2293638741149340320547560309190181821847245740937971367752988074964121825403597373988713311522682770097185,
    4591621216851220096244676842323905852179864825380552558875830727127808751889889495437208296643293744202785⟩,
  ⟨72, 5, 1, 0,
    4593716609451313278867756183619688832274952592039086160609113300928101471041084851625274205316815316418659,
    6889743620998966049681248945519681672808270126225609799207816488997556564596871606324841495755501061833761⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch057_072_checked : radixbatch057_072.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch073_089 : List Certificate := [
  ⟨73, 3, 1, 0,
    4843869079160551312857652947058476895653228861992524505107159501711234814776731746453338498395282357576827968,
    4846167197318294449146612685351145004690925423534701486910221934342399995333155343160813391779284988127641665⟩,
  ⟨74, 7, 1, 0,
    376069991964798312633044927716841236638481107482435987581874545529599546057492676559241695482001189210180163684,
    150756331808268223484246942331883605035944887203292118808883796835458890196765697745805337747671829160406355044⟩,
  ⟨75, 3, 1, 0,
    152659859499330764753567224598511607273791580266983040079219425388303699308821357585242079268882055303142604864,
    152728664389937342973887644975087043542838993206220427579543296914143168975590293998581216769745415609976390689⟩,
  ⟨76, 5, 1, 1,
    9852292166763815724677363071622362061587000023450509476342951288984513418304433291689495671370517847120431614084,
    2482558659290624325681216868819586041820844302041040937407909769516880107266835444090093249536247743860362512420⟩,
  ⟨77, 3, 1, 0,
    156396574265287094412090152735460711803838007228716924041024334023976115196605671016591777386300736842851596369922,
    81842087610101226612437840439255230597737626027039490745570513822501303739663419141410598862060375924864888865858⟩,
  ⟨78, 5, 1, 0,
    162689594777201735282442534450723462703664707839643725772679483976728115184745173318378297761281064879161051794411586,
    315372368641437614061129355349371667570440899576941362432405375277269076621508711004858935689396399595874067139268675⟩,
  ⟨79, 3, 1, 0,
    160226973942297862831406848326061650963721965448649076032447775161269166765303957951508769404642684373249600455213121,
    83883179754104318905255124884225545606626195090097836577514435416971900048009167303196562766992844864618740746094658⟩,
  ⟨80, 3, 1, 0,
    163991226824012474385896673001903169413614095650865616431520747199549384656903788695865701613838287293732688423657965570,
    85820113890490704039888484645885397462313044118290953886178682993536463933932515378989839311504528345506620304946889794⟩,
  ⟨81, 3, 1, 0,
    5328574716998009746519149058456785796856685193743709587812269455620708203555571806734659764767823724170439979476916895746,
    5331091597096077319018364175721194606160547776689262248581707122435442473818105252496256401505580002439797775896787552290⟩,
  ⟨82, 3, 1, 0,
    165427985889416386136524471912001876242027438213119217055782679224431612438184611192228206825314747589360579961418185506816,
    82795987325677896821970442834882272611831465368315516395593210986694518986341630227361087381870623528167416271100050409506⟩,
  ⟨83, 3, 1, 0,
    87801544395875366934000685107498327498079957923028097892611077766277046806636483221177998913335983433257330552660070268929,
    87960410742874239715516827021058408623603119987608758902364052140556573415300627423917134647246378041095984068618399776802⟩,
  ⟨85, 5, 1, 1,
    5420989555520662983320181260614614473884487336177084352908850806112074162825518289799551208402704771288902833763844021075050560,
    8303111189380511469774192832318241441289313134008226656409212463571560325267943247536456897053896450481656045801266748466400258⟩,
  ⟨86, 5, 1, 1,
    181507795165247205906184002205256168732448706694200164805968199190462106740754673251360980636032867328608417862869773194189900868,
    354791467890453328970271518761412261762396643532485401181234082810853291140759023386903988385895274407600074221728150794757310594⟩,
  ⟨87, 5, 1, 0,
    8491645025787580580804597334001766295446284950245710921032191912637571006890035708853492705703921195972165292769216186399733154818,
    5808154340707325473357566587122975628309895975482417219579190478395355605330092077138368080913017775312320295784206371421185639428⟩,
  ⟨88, 3, 1, 0,
    94270941642586690764238062790250090786710095409888314984791063694746569618130348610846496824708769607285842194604862735223078520897,
    180315591584217592323480450723880426170369734120603276595176710361250045850462283019136865814337510181940559705139387483807716280385⟩,
  ⟨89, 5, 1, 0,
    11714792452417633113040646538860434832667406749479632930671149011187462432688636367903597610985875984261060322214570397509769865825380,
    8525964986652964330684376963787135943282081801398191157054666445011488619601624235884877307540130784918938455278663692616001973719172⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch073_089_checked : radixbatch073_089.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch090_105 : List Certificate := [
  ⟨90, 3, 1, 0,
    3019529445543355802431379187672738588394406483037772862645434928716628144282142781297802647696043019773098071146387910431461878006816,
    5770014992449846378949873148416382139332837860170563737284986784170197926280007690456147949566730284252619138690874531842191307866145⟩,
  ⟨91, 5, 1, 0,
    11640776625307103471471299788884192849221073969925857987914565148478591014307859235672717699414948509208979462590078679331825903560884323,
    8909810480132863831520578316699890990979061837665515026751087446205534033808253896720251019595398036707532574811669653271098572030476354⟩,
  ⟨92, 3, 1, 0,
    93038376152639941464800767021385002104428769293023052494279600893884234928312975650152164255022727147449378963681971111041999439394800706,
    186252426046795516246353103887579834272194260503142572041257266121016163654415772286261422155531580390963492353099562580771439916815024193⟩,
  ⟨93, 3, 1, 0,
    3163202311304147459602891928273433740282114912654293406658690167525816538489756839067698456388800458836850508444536394212515752568692933698,
    6050393106688166399215783284765883638765579443101364617864406331136113067477548713126371110385582867484480894212059218966783133648985064513⟩,
  ⟨94, 3, 1, 0,
    190635263630548557008403753135356694044855061661343381641845796506666581753852067943021156265301214529669290872935803380893395762930230757378,
    190725576181342616983902064399094983072443775241277563435785949885098833683935287302533648051249406836422332274564047570908029641085134372897⟩,
  ⟨95, 3, 1, 0,
    6198576768053529572036083006199400114319677085997740051357508074417297855816363715784454892253604075965073161968895029676420177436797120317472,
    3245265133235229567740118616627105223019399849034167152587227695847152890316730945928721838716676486272705737221776163556505427406402391902273⟩,
  ⟨96, 3, 1, 0,
    3166206110660026739576732280754144888361492894261579572672907261870880379376031104639309812213264546314620057106460130252057854682991690752,
    3163205150436511727265610825931087342312866830755207439427518654061490003629474674578804249233534563527378512891626689327398102675153290305⟩,
  ⟨97, 3, 1, 0,
    5954447472684575712628653053765332119106094303261739538082553737442644337011432309177592530247103655854259486508049651568120883797083326465,
    2980038775244058270400756142802585927267991370315523052103545228118868850057641138939561252512621694023117426129046307835438854221908181025⟩,
  ⟨98, 5, 1, 0,
    405937164806469832651199287107354963475475193696211847264625383688085284975520717819202183615443207366369926880798697441116235396610415808627180611,
    109557016347966765300615251204742066492568242722119583562577324229205649185856981495993206582681856079714116329402946727125808423065165673957163106⟩,
  ⟨99, 3, 1, 0,
    199794958785925775064258378447942152618791654993348043948964889115301044797644751983676004138579010032747309815295031416961226069745343057059938368,
    199889468005846329931184236752202238121937943138164640883517065013449204343930379357184861893045504937040581957940720525687560423050018883496837153⟩,
  ⟨100, 5, 1, 0,
    419163616466625930477998122708274579176805632994993585149687308583811431129979424621529964410706734320664444101991552206209563935972817809526233333795,
    109092637328604111391321929972031535559203177658953981190730460676115897491804215418405766517523543644150574905147191763634146797192768009550656769121⟩,
  ⟨101, 3, 1, 0,
    6393347318844645612809846518276068462294794364552296618421329649554910193768247522845122307778696485532736882362034027897186227273639189323955896321,
    3202920205153499031949611895941965410342468643203323738472236399977349675945956843404072652407493379210638765743113137915698128577843680372715456546⟩,
  ⟨102, 7, 1, 0,
    327761627404750557532119040394438266398154146597166163284767518624674827795457382382781886186484251741549372185142476456293134252822937124697474825487365,
    213387459812052528976473250994549227273584093622599290022251522592196291655203647090629024446475242423950358614474489300275191957305665252177349007572996⟩,
  ⟨103, 3, 1, 2,
    3463458346432132609503901273174609534171220733365046461260904035135590885404428695231441302794511745557827531072772542981177800343089559359013754897434626,
    6808758160586394854604821379891828642227687700223066149373111053467166271993770563385543709029493678505577235769227388472978683752061818578820496162326562⟩,
  ⟨104, 5, 1, 0,
    114391914779799369681020241854714926436518829589562815894908534037667515097613624293606745731912740103956703457265304762303366801333550490815379253797978208,
    221232513621067541954757699569477432726920234621843851311393431868994001516679590235789235330989528918337001360405230463827849258529220284517719477818854436⟩,
  ⟨105, 3, 1, 1,
    6978980276108288983437822401786405219718486743803606662579288867928219984282019135560612489650552514186738669455257374441936532821081268515430870057160278016,
    3539661504488319060473478928148892349784735129721697658480955865611414761740787695182289972195894999498052359467018901756167410819138877479249839393825915906⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch090_105_checked : radixbatch090_105.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch107_122 : List Certificate := [
  ⟨107, 3, 1, 0,
    7252769555219393952018351320412156390180100865260879423899551817631077292388188655149962634954570950284506294686732816253962540935428385782623185920763719843872,
    7256205201352039069637377930588622344324262235335615595086598562538264660825359525510389742983408786547087308839331015203350119205984204538674911047776245679106⟩,
  ⟨108, 3, 1, 0,
    3539769519982020600444286039471463585999710703557426237418908774289465314993598085523614069189545454888339568491191382420034819578552999587765410767688501280,
    7086242745841180433020183251703730978371266636606614166976176076627082733922682770924070794057910286221814937060292294385390622771424335980730660592342272034⟩,
  ⟨109, 3, 1, 0,
    7205408325738263463569039827958037373216282930573962963315768499179942067750830287249933871256592305744595597785587543151902803770727828278935347816687898409896002,
    7198269157407108454331257774388558282263092848246174558706542578024915637381047430781897161266150720761355039062049215185820184656110948255121094108888468998390818⟩,
  ⟨110, 3, 1, 0,
    115284782907965013648589089246895336052492287411090617684914255508929055738751411914818716462585262750046775288408692731591712713560451251161867578603024947348570178,
    230460380988113414348263976853507547404505585198582972943451849164834139741869172179838102136204882644300972781920950896911366983761294050612300867282634470826509346⟩,
  ⟨111, 7, 1, 0,
    18906928180929660098435724872349415140274985847514505964703755905843755627298972939283657381378756907826956413900485482009382092361845760853803758908196421883508392006,
    7716987288725064231780140601922466029220247108585083613056339740950602647628503469533800977903611212812637893528532807018405337373644927261875018099290083167303828678⟩,
  ⟨112, 3, 1, 0,
    125541405868235837442269732841002002637455214604196387036170193846388586968555887840172852427575839650144274670201421433637872261954616246176821259502716754414660519938,
    125422630809616677025073852465989055490707058281284359517176610454809399823843420022001994581528308934361708232758523926552261151969230477884197053508450202620828649474⟩,
  ⟨113, 5, 1, 0,
    3906993963092230505676796774401942492285055278870905832038649504013007623071420168199173636995595914798494922393563248540842713455229907937589572202118136013369736433697,
    15579008082832228159036251920004044219071225002846811842204209868869313838026079806101169030960025738972596063750087711748089850822916329341755269153510317310753977274370⟩,
  ⟨114, 3, 1, 0,
    241769471664316772990533337750838096661589029559384833651026157859925207170559004498002678701679325710427467301662543600732180603302603258537877713563169225554491614496769,
    120766804796066385680630499554008703029588876169720412686335844175101448809178289321095976421353166371499170916344494938538985215247459638684674539110174161279884354125857⟩,
  ⟨115, 5, 1, 0,
    7736626771566533509662932914486918803497658530779400152582741070571670200381721600904116575724477758411062628655510439787186131702770335285710591206203424894296650915318848,
    15582937788816802234273724671937742253229258488813596892062952686915473675020239956812892437372005510129142853152438206325978220063819214702074450866184924809390622592010340⟩,
  ⟨116, 3, 1, 0,
    251202612235747926263481646677900257841260882536687728436007795287903996890388702128503233269371085839695155763218904447348910221869632977437878513536880842092013552563913793,
    131522712364416466898273583349932005395483216655654630116816247068279103159727681704749105112875131228753945264527414954210675705737100085094200803562103347570096961052804129⟩,
  ⟨117, 5, 1, 0,
    494910010245420971694072324550528610966306474809111226563141648760097036400446708468656215334540779099991338418365999302229091485238381746959965535841261866689822669032951937,
    379094776191854578004750789492684874034338028866029433000660830829635747354108378213763071328996322234048112179982888119804440682562790383940623561448019006066035735954327684⟩,
  ⟨118, 3, 1, 0,
    251202494410879218315968852170086446816820235578126290135304624368608952721688549248237376724254949605628377914524389136270327033279996507762067008191648552457817739360273442,
    131522830185791590177978818639526894190082780439091642108163400682331847813723465599657828691296806384446738028018970652142247399732615118231835258526934553155814481677321249⟩,
  ⟨119, 3, 1, 0,
    8108479881894374445519766882305030829905274080554746498267520666280054470689378436548815714564777663393001359522584506057163587182715367820959036137757289254292175071601509828641,
    4056226313241335012607918003060371983469560728644353014092689905268599190310658320575012586192256710261393932785083865525407117217514147260675603366573407700034237488307659375649⟩,
  ⟨120, 3, 1, 1,
    133981850549112880412181597612775089578078122582295769740830139331856056185729789515254747924328478237886932523185886427293528424384009336272242770660336837095138872988907625022496,
    129799118358525788132687693141277821130224360125923149493140166568714288536713020154138341015675173459637329855306255431121292723172002524044482228285724722629341930500527998666753⟩,
  ⟨121, 3, 1, 0,
    8303344835030822926155463212217423829891840388843648774830107679136277619802551575257948507741418912845067816281937597741253309977819971974699580369096124710206931571089563721990178,
    4149519530035963889990301321147105082401349451728065939736514763458973421608808953059264180045664123188863248841804171537291868347200647711644965688343519583879847842437608094304321⟩,
  ⟨122, 5, 1, 0,
    12983837351900986302188629087454156999382732670575902206868138544082790181368772273739536612615211674550077952083324093063689652555951895013225345393561008578256665439060655624784898,
    8445178069128843104608795919226185254316007492222735813347575024645081348748555752377192534175072358468211318739178626616079393602213445031054198787581985398674622661112158800117825⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch107_122_checked : radixbatch107_122.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch123_139 : List Certificate := [
  ⟨123, 3, 1, 0,
    8631130286797724525900955068897613262084423801446137896574665205259464911435825748402124406171879866400772563014762109093084169162419614979602123872036478527781755983973509207593911329,
    8635401500795869022273617660894164446631328853028968571646131157022686421687548900614111186791870362779195586916258363591130504600374951434511040089099384989981641456033985729065388033⟩,
  ⟨124, 5, 1, 0,
    12764040076691044661807119187402097076556892436059507215310708145603163442357703700037125133359011603670345256762351305656794965142777094941739695953805994578051745810157076038392286210,
    8506644954526254441525886721576191863270772129612099565230401817267751121715853260520453395909300924933103950194772213232890353488319790039839234690754548105882384191689917687815801922⟩,
  ⟨125, 3, 1, 0,
    144473813364689248204321558476369630011430308801462423370987267261682333908022036980616386983070175116052573631740524483712569886398930325131972508401333287152832257069583396277932034113,
    144735232849605837847599249900732957867613668717709029861730121206153711856841923179632767204862185926254474999709203322556859252206178775376795331116618300902238383307339782742269296673⟩,
  ⟨126, 5, 1, 1,
    156791935877145965233023745359394912727811444501466468581619928289148602155777278428714326404823279695523150138326585103934478878928404473289166453549809672793824592114290987922090358800451,
    565930203650509034025836288104367970742458024735707469092926408569439930455232058939099544485056035788740960962792684495337063624988350061503289850178532173361212562974821697908072943550466⟩,
  ⟨127, 3, 1, 1,
    9054602560148175008515870502849372893216812538629440671228151553503943172161404444164305059208575249582040509212064349108660939347393299090617417554521962395376951208338701283955913263153186,
    4603445484087301930580344431178130093315946191576205139044978201222330818817952508232336636653155617278655075170551824139480617694773086551097145142170231955135701600765303489169582513489954⟩,
  ⟨128, 5, 1, 0,
    9063449194816252117817976855978724765077033204442082333397199475919212781315495588413710723269090676901448607044393950020983571067813743544191252409145040985115065127482186960205555171428388,
    18244505341293002335828402654229826805518329357676268698295932612629929680179304633013979884930615343096484683048865804027865217907759984442298090342492670198695443164051844615697070299381889⟩,
  ⟨129, 3, 1, 1,
    142863716933561437249179976300825857132267629578744664634150458807962021094115672780527734207751000006579334865842288391935520347480417241153940076822767058913169211507864201899661040573023296,
    289616885294585326022862820409901582643435868750320782071487416763396051254664411445324328468096403605128043257523444564449315152623595906159238496254132300801079754246337565107531094698230850⟩,
  ⟨130, 11, 1, 0,
    1064359977104594487394638216958226448621684281849556815857957890626180736775575857449459087800520332181714926455574783187856446826333545836177601430337271827855125690893202939031269398626617825542,
    311275755127425181795641621973287792241697954733974789664128733109960671171940144749079313877847208711750547513403676200618402523057556268170518579137384584226400496750300976531895054696133629186⟩,
  ⟨131, 3, 1, 0,
    4681068538031314466847389816615542784867044415528684032691486383665373646290840770512107531923187752877217568878643394170918870614570151906838777749684619512117924140205976864012299216209785716736,
    9344030155277191223701847048186491670657629784152146923826241164819061098666338032924135463919707428608755776357939535915476543459517018551918368815778192666682174301260307591744505094133192327202⟩,
  ⟨132, 3, 1, 0,
    299300809537394497935519116720639988667767797822877343959774848980985260551621960312970603221509210446409536893759628800543904555117715117027029698718765987585119819991819541755808849386669181306882,
    149511468652149645145255157533463278145252331776503550724449714610919136531125033517647495223231139676037520781415467957376982086741558734742109820079862218747180494271706810511540234222600410138658⟩,
  ⟨133, 3, 1, 0,
    149502201477329229880032487785268868961043047151897608400297347040387331943248393122799752207943942548459658264698868981919093038194210109552760492934584111188241709466641481412578577686497849311297,
    149798764294658277614428058687662016074261212900148384055384968720617176313006712055533013214137704838704426421695470416973581066598619091299486024733273340029339572236002324580232284499455517917218⟩,
  ⟨134, 3, 1, 0,
    5092710287594829604628204507564671621925665388806321947040644624563299484573694248228630064981385740049051751041196244420692948541155256146338417969965035274429354925925093761210500885148769888273408,
    9717638234492515403217883858364023581812002611116390617564274313969376484086306831279037650603985588401683565622122402346650437733097161348487502827453246295954620005328965092682812250221316153575490⟩,
  ⟨135, 5, 1, 0,
    14696949392904052697267535889212871008866579264699229177531184642663900775613667158913806625613346851657159581762119820975478822695855878091524315220615039286613764830685040064258116869063198373239097348,
    9812735815897981080279299936838983145178090683308905387877474572642846082047073600954995690272937536470114280511327477538442357104031704451370739134117101414431411713188425775847447484733971332661776513⟩,
  ⟨137, 5, 1, 0,
    5506512447303368647427662726938598266762255742916306827696365230417529223827843099801240636320997620213469129576846805454737314694278415042571912789860762207928105854058974415541287356550787825774897431616,
    20394663895864665204805350343154606597715661724682970821243012910162816754357793194249635884874886182202861371140188322871788255833612646600202978312416643149196527047190440880992590817032552646054366941251⟩,
  ⟨138, 3, 1, 1,
    161821028394086399244886742747058898965921661961478619171879159951639035247454563417354227695470817199039721192553963225659446189078771587753807716864378473084668291718022179890824270380108094084197942272,
    156769349307444172404480664828483759715604315635012006127386226334995511176620552363676542495919124370107974926278219372106039775687130783466490753604101649664301989452510193966276334027560514129858921506⟩,
  ⟨139, 7, 1, 0,
    5638997425702022568726396695200642987220506301047978756296249208810047897140250071484493288986080467039288686269659255724841240023163623730989533997209273914202497813082043171941409352753668671431951141474373,
    31489243166214332959630083120691423858216265167521190006489852266759265548058718697354740182758673043235349411621304759148750363057111487867458340707520690587343306198297004874325572750229856702199692467049633⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch123_139_checked : radixbatch123_139.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch140_155 : List Certificate := [
  ⟨140, 3, 1, 0,
    334226749875295061375776292662839688139325500366368914790060039282750784887999756456132189920797954902838095924723414946898256026338185699466683057647626062159554116951857799770407649637242075665576996507781185,
    174663139686484250283857987780022955840873184640632853052635991429720411218196166798069895958017541955782163286467323152017169910469670025709620546309579106529875641867169541509713364457640746096986174240392225⟩,
  ⟨141, 5, 1, 0,
    21549433020578093755986244726848646629666255908481124305445651968336640481047026977329844177390776269873190525036031975293133099991761530000322134090775485696086453722660359417513501318686988101280830668939592771,
    16294594810469820453391039337211687008794720511164530757212362648483819188794674474565889424764284832820513822866986238638719402484938460870428763001692732313336107722451058251519978761238163909135233617892477986⟩,
  ⟨142, 3, 1, 0,
    10849361706409362816767858809049206919714797446347612151269852738875839166645122339719977377732793985329472799674972000278267929665354815773879817545380178178128149322415805048849429144616483330455203184944089089,
    5429817552958590833110931608530655990940814271830465098320117226128846870928633907656925446146592821157131120899658636728819102240267350061826893167367063928880446071102852471960526452033656153701946073563564065⟩,
  ⟨143, 5, 1, 0,
    5555207410251752055784514664430222981353295138678239771105654353762011749713021907117283904953315959144511255586615434143972704038796127355768451869601762565683720602413896758185811027510254437094865898689049791553,
    10793820059499684840881461871689194007178115450105779853422462249938300368291039381479771943660574709727992367536195709356601697958401747026557970209058448624714763048607557133480212023857563766768951683012021552228⟩,
  ⟨144, 3, 1, 0,
    5723367063802594653283379561989210096466043777555394719846943755184684572077656814204951331158059053157805534670176675029075142004583054149335539705534182786321790416212353274390474535332276530597366616578875983873,
    10951613386270027239786936417676524640058653687137392591781689253727165694263603401961055640553744028730194196631810816347054070919396763752375209300470710941428288999760858067386879689234372130148376565459916425249⟩,
  ⟨145, 3, 1, 0,
    5865935566953242211715675932838539380305740852129485965263928928540618689251147231847868738753554454947670027012403292825981640695001005405422455190799664008958748275472398024265016474039529166400726748495539108579361,
    11203836984096137801317333879541784468661206979889833643958923976484895385482196362664157664857275496672820215409373122534135504764951415026508801379309968995972646446366147375557151861756093795668614538451055628256257⟩,
  ⟨146, 3, 1, 0,
    182361252959088341020266483571976750737918425129104000521732454778466755341097500905558507461167683450911104752984007418794314260194552424027653442574009473496824472863579490639089446308511632624169856283000159896339520,
    182189225464295416685489299200126826440727701785506085467029238111466319929433270192330310660744104998741521943118669146662467241179372663846919845910167529396715319300536665658083667911581326392229324934614404166582273⟩,
  ⟨147, 3, 1, 0,
    187537737078802486034685891350694734922436030556531056642978283336458768072574147048219911000621231080706613066904419750114258938072923054216304128359276298771588568504036713831980274256313742988866204571450697567993920,
    358867522431892619071645916808862701873793099977717765771891388603600266730659340505749562256905548602046020496201579614927995965768321722573810669706562884842945174482584048605910510954752442274334561624826513698325505⟩,
  ⟨148, 7, 1, 1,
    22774656590785282645703776476552102745967741827740351108755460528814366287766478476718337120042780756470901826360919932655828112465454492389390545406065284177201846350164915125023712162948364385320976666114854478369785952,
    17507025522109805175862131345637515669557668503868529013264996448833912807931190584156271946197943060216145646613228303831817189811545999357775247918744563508072102693063743230643011395875402317322395619959261179963115556⟩,
  ⟨149, 5, 1, 0,
    11934989165523411715293563311236172700781252765608627008909156308919175973622994600150804745766664239815285964539521938648368048220373814859857654884904995689893266320130070710175672368663924089499078953879387283776545557571,
    23135045245249592715781419280933176917277825026098627099166962638408089541012287612629418116355716523398148137744845336859431231793917407836767818685891373874734351082998410391499255445387111444578158175859705585752734797825⟩,
  ⟨150, 5, 1, 0,
    758197638730122683196378343281160595809438253353893834434136226098408908267060472496564576212958843309592641624422860466334366600869294478884100764387592371790232762286959581080841445605650015844354678436173488552661068316673,
    196647586575126532369263763717695694539378961564430051291842801615379766959737627088122151136456028667704738091742296455327547533173285641239600748145462752057689473103335015178958659423875699170187301049693948031893585921089⟩,
  ⟨151, 3, 1, 0,
    6292541680163708191952685676364797689247498737495003899915850416596794332950935680381762803671209661549513068480142175255900221542753415023319127897621850389904542182622547033051980809633538867629683888789630466409296617865250,
    6304469973322165459348337102998940515978881042911192008605308429492421792873222322569326620515402134736328386740619828594717077157993783341806124706427051213211694509643204071841088399614453494734787965977544299172585176827969⟩,
  ⟨152, 5, 1, 0,
    12035993222821114564138867498212960063960378151083543417415115994724439171302885313208029585776325456665848422305318780070633808897878998117909345782167373664100558077845353863733194020357347361002244186570238716376520486588452,
    18525362150884750517497591969788549199131402061116185286889510655415162139877595480336012157245931313519265609619809332065828898686936313336164989736966703417721556649292011734912454484263337901959296187131125280117894910445666⟩,
  ⟨153, 3, 1, 0,
    12514003087120744202669494238776923358756121327348702607872455355446524786653335161203676534556235123146082903006130403629450360309794900913530824787918013469025678069679781051635289205323105067263244471102145524442712045615351808,
    6260344642349186477970557235832068918328592691332914939227586407638346181740474521000946449450460896484276507128073507682076503926682286747484371955756361485305980172654543376402258306273785075181800699745956079022013921409106978⟩,
  ⟨154, 5, 1, 0,
    200905870219876410836067819611018459535332569347776096165621866033298779683624697425698786658594223214810794618075573447126009702530329709203134512687382800844067144058924184392070764083046225993269494599863859818129406415687649412,
    388520585683304503155309015535519477699413032324875089519239019227110309261637010036673217736122083985657745598104638282653560409613915101285746591963189531557984640240420596565966175119572165528829930188026013127930925882615531650⟩,
  ⟨155, 3, 1, 0,
    385331249035146167637032653940676356219111211203198020045846868774692053465236060683498671916712686688478946748725031418732903355326231935913294363813475050134363157116973759369833360671410474609332537896796715306701451457267776,
    201731658011872264244447687779877484166418518820956942529037085270515678186456097810313071322020457780352950179411528963098425245033059498644892368419402215754590863561818940050410672388932099020013493247779099692131557264326658⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch140_155_checked : radixbatch140_155.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch156_171 : List Certificate := [
  ⟨156, 3, 1, 0,
    211148910031824371350210465957415562888531683187060596742127706201997133270205967291572782608722998087482880956593530302408358521596303816304406956217491081705512254489652053831261612703409758911626647148146835037809911722254696186946,
    403854839396765001007859536122457929132089923909755686592134111203609369522842120399842723793476284350008106005946787196441009798948941007182985677715196440566638810977404600624437920262910870355757501872434446694432064975537428299842⟩,
  ⟨157, 3, 1, 0,
    12718234667899238177008411210104377482839782108237396411553457185800546447324495093057959117409118395083813604674677938908329242200636466305285681201365328464188450897427488177048315871452183499983666485888623303502305541999761712742464,
    12724832680095851031199289863323004171016009092799528070772628621087696699530036098616200334674848004166384646330791285022714804215555787358458550455043887645955932737555762856833624361795501872429810972172818782156129085262707734610946⟩,
  ⟨158, 5, 1, 1,
    203510882775407707607338358589621715330357797987659659509217382709923843025930441423001389236214959012192857934335206188077769651928538527866591994769852474741536958411561195657209159833823836565201426719410671622277847041638636458151043,
    821139633564122717928166587237847699372500936540216851222262060274508921871212075501110932043849855320552543426355843793197503313984989082986484194418017785872042932398168158415319414873793618953901207525785733175657609642839066487687235⟩,
  ⟨159, 3, 1, 1,
    6564052570807193751719843251917364666758488418798545639954795202807447494526610496429118032160732067747682362105555977007621148515942821853642789596038463995880003215271930848688334837662622051020002790018992628021887832986596003577922,
    6359120372319160218237349826810193709228089229401089937278881512808559293618218513588923149372390946788100119746779238338862081904068795171097658799108666132193257305447027789302459256065830388764086546458292042782422259389314185035778⟩,
  ⟨160, 5, 1, 0,
    437100887318343072154819910108327620522110528014222731756500586339228081385913144196962235747621462426787959412573486348690085769619669386911645439759176578227320082395113915182521473898867838439866501410120893617099656180384188203304814656,
    638175671497054979851791394277956969947855460782183466409013966729141437893655615991727551644928824316298504653170398616446928098564521326308247147854592105205182257858126871941746351931499200993015624979363073099850338847030228465076929635⟩,
  ⟨161, 5, 1, 0,
    20239298942565015239307440147704708450330462799183702914356294127808504881837727063240928444654379977892516110359295683953349270596786137909165310157466722878500767677836893161181815691874905115150938747288156306391320507182576199994202686466,
    14196201211100279909130103081784135876693198546872928222867422796913235970841993703794405190043992848578165594578188793199192927425361028090717108282553198024874803839777515247156260090017146350737615241890245415730937293131666083843324055681⟩,
  ⟨162, 3, 1, 1,
    440304253500014084918523299890390619094127446050361117753740237778175746041304342585993722560661832951131211843762349800842061653049821850976433104773687806368782192790772905202443496657471098049761563495335358572084344489000344037096131919904,
    427183105260484124291043347417616353235772827187237860258144901956500236665799236439555385707783362281703643800834883873018500912887870573177890313853885623970785666514617453480179696157075347217585379978877705886555003376158236736539433369666⟩,
  ⟨163, 5, 1, 0,
    21351627105369103754080145871706631809825610434365346058919732269353023520503206336795804680863983606806864866551881709982287988999426939826538681892841193538262368407280407553406287198290017585629355351261439508363463050973918601853242487965699,
    13896565964366561929651892927760200778431425814296518186661172446953484121148247256892520458051546870996248337757223922787919746857703768366262469094726890447768477886832813915529828683174888525816535087703152982769176608197025497390493410102369⟩,
  ⟨164, 3, 1, 0,
    220259770862469439175967906933774371948181205706617614586386458944704996363178377921662214349576500993660599172631488353962198188008926399925313818549655887329498930379723831781774741006036044688641136361295581319194765810601954929595865169922,
    220050988024283943700606392058197318625266929588961914846620689785208056796286594619152741579701548598518030714592318033210494321800262053668529472283710290532537946707077763112089583506149038800621749971067839627594867482938520110730702750754⟩,
  ⟨165, 5, 1, 0,
    21222423339045846945041653048502313912786291257043639550991467656134558355384357338926084878250169751452518825700571541896555426509423597847434934058356520926702558855824015850673427768305664240207033226311627883141271512725271310629232983001926689,
    14871493178408278217758106328808014507762015252976574334439897329990374049972787060823584381779995868262260934730786429071480085847662011780220364304850822828238223439372265060455782584768863405891945659314861631568990347321633718410088583918552195⟩,
  ⟨166, 3, 1, 0,
    461917578000519855485860614516598207026563701590227262939603372777218083795916111952293550553907536332050444989933277065750189101777821823731509975108728887357465161937818421188862110779702197530744284259185268112010652125403289091303257377743046656,
    230733783524492895473058674548831412369429998567318112797903527764248735408474854708511946226911955871185502761495899833562892683502167406048325446957450967286214083603535066473758994799088663640355864181106190584441726277923210453181102839425925185⟩,
  ⟨167, 7, 1, 0,
    43665653193079957445811493339598845062312994141332548537712683777694670632329246571673869145072487659212922359308282413276100481608140859556795191417277562805388833915809216433565539887164476907928349424625248567445288952136456518418227549536184896610,
    28898076123846169721068055130035511819413277743028543820992998129381616897721835236355860253130015342552876648657271765490642021419936511526052006603503755387539912182666177041846276214061779673596375600877331100480583892069437416031012945317580542977⟩,
  ⟨168, 3, 1, 0,
    473003388196413766186023269428497284315897454990399623075585322381874437093428108260840734954634208772331149266981669448572214882623107805438496502477385845816316719609844090774505134188765211077229732483615822006959320317866220634165068492338939069441,
    236725650832128753730226565451975284768401089025099100025411602108578362954858454169620471160906136431954701565629532079016767098395914727951679308171398231212599476320644282778663753711876298042347955604461239483568900104371090562861973435347330139201⟩,
  ⟨169, 3, 1, 0,
    7338726558250824069264417636303036977890657553537428824392942785556621031294576136227623021997013224518763815316697635757141361123760719180016223539274309277871039879251476843872779401567838269681572915711231540362719537025296245917125869050621193158722,
    14663133022472834357830206926096659388372968264568551668356352960427174348881011749979542401177487239077540453591521824882328704991783418261737585584094374496432641876028200368688654607448804532067654015401852651052463029379903096807597475165530811859009⟩,
  ⟨170, 3, 1, 0,
    469227185705145746195732186856796744039947904385761286073462741492055676187682590665924376366400121525156240826377844536601851632151601825341061197827740901735181617505716342415994814765611125598676306942536282359745880399946593980743338653997299213008928,
    469449143772253343920298554948072093352647825724847679094857175728828840213535449261340245691663875064561328972091543622186809160343910612842295404215566431782089889836181075364570017867885233236640182494277642863380008766990906449782156538992095437815809⟩,
  ⟨171, 3, 1, 1,
    7757033293178259808149884305704510940103854802011320898391851707966644867512366606650307782112285804461873884152440805260477829036002214152040859177309746868323969565517297582777084445357411353831938162503600813654262925783599808629810736101232937636201504,
    15022838220407568054947501612369309587725947102258466722304327507052765245967606990862910461569253295305103617987736030862255546492690121655562582559936103191249132816455869683706407736842680639204776309163634704024825431233508881851060295850172869083399201⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch156_171_checked : radixbatch156_171.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch172_187 : List Certificate := [
  ⟨172, 5, 1, 0,
    7522896143964468525325011504903292325235637200866316368245527202328517829726128817833814604089081253689987624129652069225560511592951913746456867719203854815288549639692498601702590364225485290653356708247609375567100729212195466197487531013191873204453440,
    15718878603589942011410077259906375354277101966893996990911661240638828264171709994855559265823921147947654827391647458556175404417088318772055339649352742965234374556774934576780954167506358537949943149830242290055320484015573409599978265601810793411641476⟩,
  ⟨173, 3, 1, 0,
    15630891986415375076349169949983372178984745750615653232202820519006794780986567162198886459565122196669277831672369533470542860505231592547151748957128502290732647257180115784829134829739938506580149611046863786917358040053055253179776317605943530010866419778,
    8183208006516161883692452818749569310063312743281721572551095242735592264134513677122226567770214949440324582643378202638086678549095537704973289748217185317586033438318302752360678592809679765072708305482447655513862604996517561424891273144895906502311740417⟩,
  ⟨174, 5, 1, 0,
    503004544450974312048064672628025776699058172353050927365934505512129783274052134228413144453535881754304336226119718225050923992834874879944565898786494993896642301762773995906568811254180454813065266934792981922625834009723847978013122913769794982290489378,
    736221227336079402295335717404267883679642811777668475909873861898960861524031115503003873568404181337329702483237372179011169833061403334328399860789810632564712755665807117423411162250460936992970288431645505085921425846916131816936923896575295089880859684⟩,
  ⟨175, 3, 1, 0,
    7702954436939373060714579369947226564129073504859632768236969362434936201780793845032236124129136073648698606335987126145168148955531756868548719068862562144616263660291231086501805592992304079048875952633661025378590979999423128853469933453594767749554405441,
    7695688647219788263243662066988042531516086964782463510315737401683092040359909777095315683041690210377675712047571683775237972632892230897684009406063601960039628020661193457171791545419682839598712894085963999433632241094105799611716487090273870586329464833⟩,
  ⟨176, 7, 1, 0,
    1292548640538333752995482827443684700100827526996360519429336057925067307566523627574870642877714392650806967917861845544625893641276768662279435926520556400626439436339914576280472360187239701612550007865594742960848588856759517617954966902897836020111387753875462,
    528461438361450557446259175984452899457881776466503642602042919425963880964667245174125768057230004276596586914233278398488377018265039067645444191653483017768833323939240717640192270382505350514652672475438168724604059783952313736833353804700978002438485845413029⟩,
  ⟨177, 3, 1, 0,
    519565337531546752216142156591623352298794519087985894473208814915834073479386976493371947454332949915495389252904531423975201117752146573960998828667707409021174159246309893862572028351257786461518009233525036481003548018527183641861328478259664154229969147429920,
    260290293145389256553398493144543031383318184302734630860491351958697469122772769600387829040383377692325061153752382939366292600383120860186595810116195642526619112777802265273396606662155764622701533532127042415907498395153875964256867596337147891405776803137570⟩,
  ⟨178, 5, 1, 0,
    257988325633362027994523640068386720072361996982913830982060122891933998946361784199438049320195773192302709171508970542001751029522444807572214190359914819138877350765862471818961969511222475904843344191297655725578528395784349206675826322250864822191150207673040961,
    540356553914880368457789128747829065390473558431768401676856846750362221545070435706080865522705715027445189396537141713288823880110960978915304641409911532758310683833379624453337771604609689573913301999349750003692777373848528194228248288555841859679245910106279937⟩,
  ⟨179, 3, 1, 0,
    532302799050739278610342037664680014626673668500118384401089638504143045913967208759311139915767347550795647219921284233513049714322377456243255393312268003673141949923201338760901280858100267801579124726253541556307171895578140412377136929246721705661534011343800386,
    266025567541301338688345757253017497550834826117494808443709988735880272973819765574996633490209432635615234934327792807635888571550197976212607945657043866968617558531306857441666863326916311354264718418517634854194583362812380272004678543536820897575624533783610370⟩,
  ⟨180, 5, 1, 0,
    561837441301317178716128959026682367188549273548262994373380420119281279954558382507071860199120948832871177794253915750257944461209702950563224702648679349334113946099289794118558510965467116128464126046522033180124776475257040791845177351976251155098852396334770552834,
    1090406051266872710218671377530762315848568378253131042438578890746829931318926843407361595312754773511544353962190240192275123548775105652967761315844721031015567785322226158269931511579306779152310804266178159197977309233144926833597548074182690721009298891033713707074⟩,
  ⟨181, 3, 1, 0,
    16509204605393047906016490430681637390990723484682991162889403333571239812009380952148689802634233140315728994430323172634971124611847162568899042767249525053496561488717499162501188745693123455135409667659397410535504653341971333577424730600712770051899665854664606753,
    8263175131118530560544406294066274407603953885400981300200945715141133868562203888795806677757691354446177028044434755002443930394451313201715325474384587211618416633940246803656462074009220504667854336043031298015808749718348622669843721261609676088060433481111472162⟩,
  ⟨182, 3, 1, 0,
    270503825074192924213734326165001334574344059614249815949660216544980336502033798880435083252944366269984201321639838634147899820430720627232225042524204191338823405621734315955128010491705246082995158982649699313681555748963493401612764353531995474835990984359495682033666,
    541246018140463021926391220747319878200151744842974527836910909088159767126645190815020764949578554228038237014685223820329499677159465806104677763191621943180599171079047896672636665435872244112836863582463444097951815738051844553164202261572904579485560506500424908408898⟩,
  ⟨183, 3, 1, 1,
    9205276836609255490311415170099010521659761321915168081971753890758504360344154658976479430716191197546137151986932324246332518148657700540931358785068400907957980094290068421887869300168588831124166440351536207178666116941892101107088271063657314625784678363084930307588098,
    8943233986720041304611218898671354974050737262855700796746451142151235772037185013622608686145559643130903250977557381010035376182181732674658946153520070027074616500877205720614048166405624584596876134047355145940377514767755003642186689810029603354562807323600619368875074⟩,
  ⟨184, 5, 1, 0,
    581022585524303115123336232195582933267657517401922181859666848686189676783645953404231545845537646166263686859302808796932726688740712961370918932587339445875504109375196526099525302909446036324595463769639691768823570965318646229598314795707717084530965200912391719669074020,
    848263791213815840296449158672966134294454701048767023445770300100658684293563469489790891192386629321271571364919077969958655667487965756438829315490309890125120371932866464113310401785032580052676663248194998128011588875581096318071237208880382439820492352145026397415477348⟩,
  ⟨185, 3, 1, 0,
    9426465514783129890385318919827890610026539780308018603603318586323963594921147592294247209011917123471697819876861949727635980564869199786288643550015117565015323476248724108717658105379679175136353665685291035291579682745471039471544313559852728968547015591531915991937189888,
    9417556356068502176217759493319544179318515928748727101750876634080546951217506434662154325323983909311321822107390582313292648309443442643680956592855541967299131603008556418175978011100099402036978873388522433263880129794145183407019982200292310315081942460114935745635943490⟩,
  ⟨186, 3, 1, 0,
    567251933743502138427751013008351362342309668079318816733756060166685552687803954297330144432296077911888454585756721089515172819059404068306854946955140143779954585381095013834113602121118318694076065187981257260795017175781523934956898063839478403499541380040663744363800559617,
    283920527389106254651185680654815881531770117480293533700931690260809922969792743121128751700954531995496849156601442387880177713701267569586196803412112636258774086465039423634647324636927347848618797796948960704587284470753713702908091293529603684856038882805948950464690159650⟩,
  ⟨187, 5, 1, 0,
    320214209827241040359397383912107234110723254825211935737785424514209557945317578323050554997689617579997817574703345998117781517747951918917466086485539767617302987867739065261632985683924223262823307508688632073982182766871358109400790354760854906927397566431415437539528411168,
    1143947373124574098065653892519631301449320340630750272875058112155841155263637326705455643452376219893934195843780130033493458894207109047428752734841523534741634711391418031638800548325360546296687650148962973681485153603327814529918199867336210710195568912728517153367659642883⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch172_187_checked : radixbatch172_187.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch188_203 : List Certificate := [
  ⟨188, 3, 1, 0,
    590509280054301911974227441225839078831221937989528891658743799291826776686133060709390524169314925166014730292296204200679845455686987853374889369641978402707065620627437417761940907944199249125066244724736384888711929040179111419454947881136983561948770064869105417875179809276993,
    589951428636253796288197086809099824640245868771965821142391426374321435546398189704667836867522116867243109567953013415243038890600290630162274957962766168201455362374240261166429946970733257290755766781363716954440086231989716462695771076620202324917708005694192670606866745688098⟩,
  ⟨189, 5, 1, 1,
    9893183944305490076558635351421787617875458198071444018490050931402415713070030841376067675147041735000867732394552425398377804117232348845689144740799632311110515630678219188057209748200357377808648157728465643831162347073162581568865524561831482797025979836108874208638541307709569,
    38373459359147447847512963651030425489672454909258627149795792617293371874408260183785213105230885454174764562769936361902718832604607594264761432595418187960880762525331476089800966040234879962622399648493517031319755632401963233502221003840407159639662503719780297474709192062369857⟩,
  ⟨190, 3, 1, 0,
    307006115200804401295965523575757379790836817302033418744016561093456372702941108177039210281694064540130690451962429135355353919669225519888627520277773018059056120430608381221078540951095155575257275035070061368548878420838735560217968637589851897253878541115613863660524197405296706,
    613413194338426941917489103806607666504502985670503994878875951483517834632301709776206779767475617596934721887280060905955771343194776121454000090174566227781822402355351454886893103327368151335101211787955777129886051966964435724693257704222066525669052997002508930118526454136341569⟩,
  ⟨191, 5, 1, 0,
    19648101205727085504300390631067609715543651329828142974359106909969565700227053661383663910928324282906992051558313081421465369007148106416470717259034115413769895022841679834972173742130853111191675153187505663706365849955789179156053621308921433946665292816072662613568662462793812097,
    38086221721198207603385018117472084897829394712021062501401705534975169600584019328041628523995414354896798472638483953065140373334513386087245765760798895441895601992635099186107321359293405406570753194208195670546262833755345775380508688871174526044529575133297210301485361332701138945⟩,
  ⟨192, 3, 1, 0,
    628413636248744303020615527760212612685648833766545753068999811504571702599249360169441664559155135790308262195784020871781498054598941239707237892828518251042174609840052430695013961120817478227474557183145196840524294321804661755497089030173200932688480206818562736146962018980753048578,
    314058279939202885801210210044084279223268292242536821103194015727384966780341756919334471432874344996222965222666241542501809174037412906173755569289620298733624511436405209882141191189727904807482821557286726878417065666338868902768861169799228094246053792287618920726469804090286180385⟩,
  ⟨193, 5, 1, 0,
    39628424410919580020011219005493113946467788595267928215168770626426297413953114322455088055169092043043473782807130766998711483720038633542941999970620931280605441226094040704934199612657338696124229718715335791700636954789617703022579657707131640759189868388314609871975942726131440980066,
    29569341417756232836509096573245085860666239686397209769915724722228486427153556143538433705813763295127356886673234361737163303958280548519708564159588578326509148532939725779148916084239813406018234677768214038277665416156186654745076518932693210729265905341359488154649701837754974995459⟩,
  ⟨194, 3, 1, 1,
    312174227362865007967662823720908191387137960963785716364292570557356305314943876127319944906280426234669929891939463241442251872458722440237538496838517151187444670080825438046880291156546362221016548200599763201771515299404066765459027849787474279739473080312616687547660238562285420873730,
    633760073393556068264627383480819095241766107605145493112672677700582538701311933788416273321511481087808885981061622112284741739437164547516126503753525602013966592246220104886033918266310483333996546589276842376728800682930828918252159526443299519787147483423185047038411366013099346822209⟩,
  ⟨195, 3, 1, 0,
    10603206501757225145556986011503035614091861340098678931009233217448286980321916491960335151878627782501840808867761348882316834112263950096858252433481033487482878572239346087832156105613880931758588031459307214287883809461538243334520029921553735857635626234420796778880049825166769321478210,
    20280322330015725557128894892361194926842432341083697441221227882632980915079860754103927367842861894402032633429289922774097077306804747768241556168112897804102339901383842185004286808412571778815658106157060940902937315362759100250394182976593760309527685092542221444988406450122376184072193⟩,
  ⟨196, 3, 1, 0,
    329957451493520093721615829090400358197775876488022857156840996703652880979879487400105456918675339079018590097900505012082802215604872735423931123471464855218902751407253929638457716342657403029592488805799522976291462745165259725093569585497614697688449163447118914626113799628882521649906690,
    329645306421000075366653522594444713160934814531687893757945305374780938443081457246197280683623453264201807556646848566364677948416366689842784746440897066492384041623195187590946048431354068903409063402019931395236954673350075776442989317261629880277355390638784834750711824071121285460035649⟩,
  ⟨197, 3, 1, 0,
    329635246751887071327200957149029248765578175271937186728214244424500649867120509496455152498205396383144494753811537779013608452598400337609796580372946602644947801826604755079005564118964533037467931697194668731028686580013898135862599758129722261148572757055046207439434705932321575152977922,
    658959271236490745680157067244740758728939880731711133699936830512015493704465879066215507614668750516305909209526109161653461852969487389156518393661223598512226008549016306580897680951476573617505616791580990277963476521401584485772964816183789081046322502871961850132612183288050131658604609⟩,
  ⟨198, 3, 1, 0,
    664225946064760666457931154033631175956468557520710296071406642331289282174762072915355452538568658740672565421728748455178925538088826209680726162123446541383730870523293889439545328474234079377791975709911691164597820008325471907336013514327244284541458360902912304709541659729675033088530383938,
    664555269461445038010987605107790317455784267922035253195670743525417214690293027933376780828319799638668273052942349885549595427424109604678489800694343463908897915708983307408328437723403397390943956311102129267839868933406800332188599257084112958222069023822715314368756919508813271129118507041⟩,
  ⟨199, 3, 1, 0,
    21602676767821840768780576293081054523929634188002263531341995377448726083624059122943842998759667892913576474493055642677950288604442319931443174159536663955836163298347188110314816010195035434882174564909347060901826221785036882164301332292297661815147362910770742234978896930100687337031973505089,
    10812045769939803519198591494324596082579110155055772711136824692304960636622749888544068442277880221633507746880774562908686912614125167987400399071441934451599634311876688807287547801933665537195719922062053602439562507740253482050777716692065094245739178925916772726770451623626701787632639148065⟩,
  ⟨200, 5, 1, 1,
    356101350714576812527893255363937586674647001408791011434717120123875464937753828114823558076034455826103425206719282272320483495288438131569380008688310319613293628084316241693574843273170131046112700331800687624936446109572995296626133116954864739774703635138145599694887777636636176679917090572320,
    1382570983836424675639945014991077938350990966292415600326514525570052024665251137385952809952125440649522414049563267992788121087820853559198056933857806162345216030659585650697733992428247337242443837782128117690193563779975817265053274021124055921135713911945842104930637978617741539870775162538019⟩,
  ⟨201, 3, 1, 0,
    345638028152779853788676206783961944064000076187648137761866715424197640711160351866081039328464658484535011255406286569989356755693180833737230125269207705961006883997579092460290716433158777298806030579519618489557341033820611932534299027750883666884330126601233584555224216247971373714309436736578,
    345311049937278353761353975179071757103139249760734709717250056407807293922853364431536508531226501813768435920672231140420776036680734366957938297692399671404960051633243061739404394416001747320155048861648313288636095381601381802191518199371304028787345241479240222791203030741382533502913498613793⟩,
  ⟨202, 5, 1, 1,
    718580469953874842410418926018045493750856909765931181399777299277096892198897933371356269285115962117747498767151810137480348134832686141360098999715348678265898814518075411443546398752202425650523599186203955365949877095529863061600630878702586644749543270805734513855098566096075815796252332458643488,
    1072858457226429559995982254337737313264360133685234455320178234624421694634263073681683527232142957327177399921722942176929309435924405036976345210334489352808589566516555941842835176378142112456804718281140636944042232918786328283098229719605670726251100415033225171571848492444801897429826388943210564⟩,
  ⟨203, 5, 1, 0,
    365015023497647346196486501322669336983567390020951705997843576754122613488530879253979604442700851191445974634476680942391052377978855573928107467747844544182944595058899348508743569962285970582347789141637035267760126428935628946780829922778262857869392259193277659692288238568145996771428221134571556,
    1405026463658708609840914493636180767528964894630209403393133020339927083963136568690489292122963174289397058401931410047694705412586617435947041814782281830360350091258944110089508601428978584883459388491304298724969013227954305741805523168673262790236729143114723364429233207552499197394389698065072257⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch188_203_checked : radixbatch188_203.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch204_219 : List Certificate := [
  ⟨204, 17, 1, 0,
    5061636005139103648841103532636643477743419555947387739900874071785796030218699505861981441989377690727472765946562960588704087935815683639594438938181310671249272158958503813199409258182150867048724219751934075207747155899925742321699057419028504095504595216603554908819492748136383926031099966615431127503,
    3514027653031721639706380114174318318095533122473868515808286904961949736686464847177790673223836420401301084136109348175105882089861805196586671802782775857501094459180143268121601845407846813832471429855615613417075282085222671370641924973572797088483741825827965274285479900344122270283447806697224378727⟩,
  ⟨205, 3, 1, 0,
    22822973297724855387417108700260598600240453107724569367685293602125862620843227698673062166546113110556883042672155134341068896430840195796783827583226303175309921470386101025573015357398914901584644995221136560813941105447631494208920646425072807962492033336485868728619467957446938759007177475522079785026,
    11949475037274424023219444237111355962757054788640491415294289344120121590668239318133671219733190282542093111417844566681659368484613013196009553245924169993837225355175119490113891227775597408668175356136397283402489617362386935912378584543160549063333754100873821019058894721808057574756653916867583280162⟩,
  ⟨206, 5, 1, 0,
    393948626471169301932606385037111319542081365131627818203337211686987043293438192581629404759974457280262166243855969929820379309752771024619458666422912231500412454705126113032581385507910616946153084089188064686051442373515524756739422519354911927031051844612773840094932683175165989318893001684720494413860,
    765445975599859597510532091747938418341347270947689165646367065110595854501771166232478226324227052519763048430318099881904510810944672452889026832940034126770996586974601681936069276740876398037524873831943587390810951231340019101156565680836550999110779455448002892598851888855910995414461660374693139581953⟩,
  ⟨207, 3, 1, 0,
    11865148443689369109885298443077532001616059750182817474015262421508808720153585772525658875602108659147545331146841837937292969097363514287282772946879458137621192700880382586845085250851086254350136449755559251993066871745921192174640199597632664479373530564291871993071023164254795369005938855475513993005058,
    23752734437647579661279303678945392620633305694876552182048122336123226466054388653831120627705967505126847799489283668876263821808156268923417374549895467637322279197993010838017698467062198241768442827148676519299081329984466668720145331036465995040673431346459910151730866480819197430202918531781438623254562⟩,
  ⟨208, 3, 1, 0,
    368909464533171813656473673156063374436991655098458402989379544428409367611166939789182529186855693942238323916043743301379663931189493269688908945720089700665245028957041613929174311982964675883547139644836888644144142473145167210940203380110658323842463541144861143586636856226800182953004290002640064275873825,
    737065432202158430566928939296241929098813047522419569417937232891214168234169244323189443000749777447319024573420586723900896137342681505359652780612658718785648146446986309262050805798416824770124395682897436979949288681817649412216053327196795136000499459249925311967706211434966032373971988448051266355003426⟩,
  ⟨209, 3, 1, 0,
    11517185538167234299453060668989750654110096058970613892565377856221849841990377954014190027817314728854098895170098957019248474140406713842849026083705040733252753094790799101004826431061129286553012698995291868295063916397218740085102806648569398260349788168110808718275243737229847722001267814407343070838784,
    11505236759955855357770649518504043548430856408447013508495754656805359513428404963732082677534444263518801441868622694091802497114643091548232253195164184553706060038843901722069280256938720038402370174369564584257412594426057965152998855570312336744104003450794214518501670143103220287926456281735932282961922⟩,
  ⟨210, 3, 1, 0,
    400589680382307275083825266511909820131094434991159242362668749273288660223884482190268468968648369373886178970214354729961227967515876428826872002489456463682807561059912033282563833259270877188055736915717682141786385617174674989373824411928081613374429557635527824712512040878336159153424594565340712204856493089,
    766524859429000975018229650139431012430196443287058009502595593746215653544079233910088299478777060102779434326672702144195716202123511307386702466894869061498246458501611862266770412782190131423553199494046213504733654790428508511523014546249865812080581345552930415798675312768245772646178153080409289575352010818⟩,
  ⟨211, 5, 1, 0,
    36193471464000477285713868079566967572875104037134724483298590081284239975183161630447133461979380604094533762243015676561022277528060989033528233672031406741420992995015060928915849380218018867135398593839916574153561607433679748584717654406484002782399674300192991801945829449078986874942868155356103118728304101505,
    24164701857792667293154366874529606810449054449546113202376398370646454141760804774232494553620958578487825772307644670693935582107495027862014959331036411219595852557067051580482310928200788058599610841697218375616514707890293788153624309341786146374334475129096850965144192147813009903045900590227679560528381902882⟩,
  ⟨212, 3, 1, 0,
    12088069053515504934802305075685653515290521175608460022172443218957858320442503188066513190018688847185593850891067377608704908654422560376351700525928663269826445079583246412403605904921412725093961544244873774295871344601238740242270594130729285946337014340418513076060073638956255230173112686686756619100495054849,
    12076632466518823281268393938694710290350510891558978674759771349893606408503965286688167281738509538554385376032143763269536802714258159450161510297111136692060726487074185520624893211003922221233084364477481198826791850990476611178054049206093191617811004847590345922608249582052709452870172773345473375228313732162⟩,
  ⟨213, 7, 1, 0,
    74894071283686107193370272195461326694195361638764668755485206831633275091238744720086571562613524300821147191445074690656306606340065845612854112397038695432316539524143321165195805231599343727724357613480553208766415871356621045393121810706577551456643791430522153979225859170362973393590346480948622122980321859340320,
    14344668001914675601580673649542782406025109866395746163956162422562741683055889447587606153284988731529278149629380666645651567937879170810267364532485461172528441999480577243236872089985787372453912544748491538228367435899472363066616523089865931651901177714689509500729862501264337469239682524121449389808547938865249⟩,
  ⟨214, 5, 1, 0,
    791840992132710221070502867098892537285657829784304073477275765071505341886999256489589813668611885124701984413611135045862482286461924896527623892932149474643716207720980937779290037989043657664285345917347022218676056822746894363243989386146036972891469416838470236871319361888498801234719033676401189783733090576862336,
    1594815605954565303644225032097374468004525358695296101105988249550300470832576027519776094631335656167971806132680099274151107704343208844397913132234870168518434122917166876956873489318661436862013846077129410869553630241363491631624841394977611987247475615247097519721674415804234542089832514884853857995889023528308739⟩,
  ⟨215, 5, 1, 0,
    13094897651733725351785735225448581303694703612532624577885976368158793266146819855992892714606856894446192458918397592573021679629244725508829172766925532950727305359552146173422019778531308572352071165410322418068599301920249824196516727883931390067365796944072894897106805973222132379669327153358558009944342724348022816,
    52219314924374935656482330722397755636508862712769554054782183579515135801092702675102367518332141866005956278020540115736759484275277120193466711786276509769927270262817646661705657325887524205822977996525133539599858491959551757663881141742768271043828650490972816867067251094727029429036874992957680138678294067560841219⟩,
  ⟨216, 3, 1, 0,
    835712692904710487746092822744495457648486018216659125581854719585450407747944629999727146896024027672422877853142312804830678742258849524524268347753514726405488804412818541862802537246817010980176443120534453044892082017823392155152308349962560680095550157083507242641412594632566681416714344878720101641002395520316998690,
    417467773980767414009564950534083212742123328328520596571282247572566176260287691390136318053964563514277543491239799196582448275357495164764887707361873408507193387770373789473854893090452341489709266357097010544281628774330772313196344024468587078169295445333166866423345898805054423212790081391738630250046294775837000769⟩,
  ⟨217, 5, 1, 0,
    25933629177190832923771246493296858415950190338843496860449518438808857279070379192270848785449803068796072247948237339887993716868779072429284800160985204676588655728514685387709606025282556729288518929177770301729455719680245261704559478483568181048924630161893900430295364938544477899343617243374044608076406458260857651328,
    52232827222353347097380931076251735126395788653237683420371588090572505129308208149030705253539714587216121172720712344157120051359946389720164452161264160404866756808641636279093421004295337658489197389472574229328976130443062966423120784783562013765471920094089588756742806825753834679134628119928927203410425530725156555841⟩,
  ⟨218, 3, 1, 0,
    440832516170508813954144190536276045309769627220077030335896334402894815086704773198591128696866510743391896154195276534822001870622090743385549976567151631731498935538339390999367444659241413888264746922909070482296290064279375428008964432277712527000501395006306550620585493060947341146780964630998445685271433394473893167105,
    842424281920574032777881872462915504636516899905278752130029363005484781041420055180228789681815276357809552802104570024133497763646064213136852671516603260511050944338801545867982458526073781582511851986252519512163672633801263640417428515164156049155333445917986866106339701713661683942754302968579771920006281131549745285185⟩,
  ⟨219, 5, 1, 0,
    27397612998780298833612279733403130427931174411671194418963471032114572755220376513382942440666096817302385634748754305563153871175662078241637770891387102867781344573740638096786593594416627370453308062478074380307553061663585298529884029140671113633399243215375034254660981377090602299954328830937754945241668665222291330829441,
    53112022310598711230273803674533944945530346784585883091907216912817653678496704559609780441124179311749972289845707831970817817434141839380218795948635866218962319624091218617252026719931321459159980697801829012544022675467074904199896711311411255495334724270593572030829645651522749834999112010304803753572475560442523512080385⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch204_219_checked : radixbatch204_219.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch221_236 : List Certificate := [
  ⟨221, 3, 1, 0,
    862615760263706138007966506639789634761715570319954654355076661105844656672404973137015310293197075430940901563289848074853237673198846026638163411741520068810344578675623404899039942455420497210171996898895177069722999366038309772263725832567469327140143617601349148426057786375190079073239562630631705726079068564632202322707456,
    451425842456768296772693121921454961480531596384933998256540180121368913835117542987354545370510213490900558933291623989804412551788252893545764267413013496321875624933625702353188383812960572178248286386773955674590332085228038452994500810880837360858736858842519095577396605306640224866732029374446309188595331591301155518448641⟩,
  ⟨222, 3, 1, 0,
    461848029550149633867690106460884757505513928420487046942338785087408590659349938825056468044704969386422513226930791407952957242311229731234361024417790502672387914792986776934391847036731182213121955811163145937728860960447859022257282408946342342705185779106528400210900450796247599251950495722715483336494481536579093053235561473,
    462684556456513217033182762658975567424592370628922395671997121089814483978804340417338987544933620168159159006711916554590621143490360712177203852930321775225701845798453159519459205098505687185686642211140054443456527762625023057851220891078552688758795173559028654916299604921153081467992033648715080619204966643297655775233607681⟩,
  ⟨223, 3, 1, 0,
    28700861210165100850282199371926407795763476599979605902457164398106540194600001807930768470641770052047069051729275175998192102907013897720860046683522360470722015096977680331952556485062735951615420852441247760193998954620718495469654449746428380680925037003337490780236087075611912079170243372923689381762717394711162269705533686816,
    14343646561257884460117242095757569499144564124289119624453715503540382314580065725169149017106430128778022463882079050105299005825675275283844790390042587877857406310895722835726502688987761604992074183892892632454669869567255851915264691085908118828643056178867768900206046649575298749096176561269907434780252561557734406920799781889⟩,
  ⟨224, 5, 1, 0,
    1378768142236931461699267008951737126903188214700345393410517652755997235879252316304263326004789073672952216997681430133674564480187214340949145261669185394904698497133764276304038540219632315867481488081363244126240296733410604228003801923667612592877556047532926546624017163566501811353464250061436222655174877096200146104506347817090,
    919746433933234767184282950342851870579703594311767531858205148412981932008485953558116353819581764716214062210822459652903012992746526889783955327282160666414802056513168210510236997382563471188752978661124756752228827958727687266078402198036577396936839585978030186612113712521439728035030802061180917119499030333625258886695376421988⟩,
  ⟨225, 5, 1, 0,
    30294241633177914480162652157576037439190395797984096555863706391803347539978986328026881396529000446628934730810070558858768448818300493668435087923806068113638134824637425972146469334106795461297283877509500057685431025756691063821445927131720510440539438185207370220188726554321664826116167200859652164728469358852216554083801585782819,
    58794603853445133184553454759477493894205120247457622490581174642068780970882078948409898768483558925502787468152280696284200524990953973017743745057033219042553134560116300161754979177182168147248764420139050820284657182050642508027067199152047688565976914264961882537424817074484979237100189668760708699438792418861218620820274433560580⟩,
  ⟨226, 5, 1, 0,
    1425629714028849658657924184496983776263340313829739232264245241789515435504504057033452391921457485238064575101103798537332137698622821079794238364465275096968594985927743603085783834459890723467337523772140752543667160877904179219830715848249717253245208906955947300314698811340807978575480256197870463680419614174523527495100698234718308,
    927173762649565085153361925411521842143758106446967934872346129282804849213303074982905745288525341101407186122451101011826412388928981084594505778394200727963247135214055046919534339163814552128195146269343464043255507418634579149809306386105910213123382315048517830472032311156640450935442176767300819415572852065733772026533235447041155⟩,
  ⟨227, 3, 1, 0,
    15525534769960488404915882349997455936924680331510687660437305354889091941903473823191487122356033569095606439921119169365524613246196058472756524296220371861562311611859535851536133472641809664197980321786202637826135637343191746063442344334726843068328693673814617647371511411147479462088629862044840342176084645278581711645638044539749441,
    15510859902828112491081922706485408367447725965423481098121189026576226977612348411865764461847628797929939093277404281879028152430081820597050242212840989147282904142162165196763537716031565866242238476373275113100784612031535151081782882027151819484766248735664697792174131497538441761904588102706995097730867290085052042930856496860266529⟩,
  ⟨228, 5, 1, 0,
    978124225992233837513118655606093241192557905069155864163481626241161165201514994505800193750025460488589273097172835314021608519154505090590955905718764468016291412135746992491159243297975316181669419112022292747322307694683322396816880837038821224860001916776712652660683854958146451859181725514537075894682719924685603254566791761353572416,
    1430218984890185794584044331884325642376699731417453056504105833820896083456246158362782689100515386323447154957881156091831112055759670680617250394710295737829593233795994034138890684325785527430287099254637146563494942602959597141369986297863390085361773721921859925604095428746555416985743771448384615995718679752098065380831234334533879875⟩,
  ⟨229, 3, 1, 0,
    15430556285807810350077265957377833032502197006023218777217830929652234692251347693314474634055555453343006504775984202952595388896477185837003207189838373660171780653607375170507649264560976806986323575718783444018755962140747537140206202939589254744232187324677046631889554625795087468097395112835732459184466605336539295611882940979069616161,
    30832370114571185581928737632908047772383177562169258066633333137258630504647002040708660253674315420693552351807104229013486558490611633244378031442405638477320888439150739435322961166346156291574104482983802562016412180256148043626110493095005227158604343163946335146988399384829044575632088035672871672479271991148850704195817612795118157890⟩,
  ⟨230, 5, 1, 0,
    30366105198169800506481813864993369182837483476285209694025341814500248351556125839355932527913459998272214486988237376763530102918916993698913726387746673892465444823261996495011316854216725897586878302071306920371239036927343603261148006082332166309298994635843724237042138401196408652949843941772966107803390537214748400090337128144774957059,
    61198003032546152584177426762112302678020981319971802733821519538635122756727639729722610383179174076926181354449749281709259503631693554393827925277076239745926232829509528638613685360763455708400360687989259732514659130748878060542629617673906282325592278556271675895738596662730606894008894613233766556711811845615234613404405146759385352324⟩,
  ⟨231, 5, 1, 1,
    62607950431780306212238088651095051912298515418841529975027740675811912821048726171491470497526096600856415177195980268665410041493654821731720370601193608519499679861166174668915020946906473594646091336728292654127104799865041473032745922809033927355243165234621034054394377025353745065994872414292456662011150478458493011812594049325690515357697,
    15831708333728872041955482129676332836640501085987880196134055195060771833613777773818740871749608488506736981111935782896031484603593052279757898447750946020176081915633139630999643892255838723871653351653070475803893069601290297282113099228331640613668218111356214315642703882512011021950793285576423562716749124926757964023168397115544658119681⟩,
  ⟨232, 3, 1, 1,
    962600027815616358785762688201804664910097175675347599073899555343760335646447338588601719078754915526632040724208925178926368354935366822575798882987475091920955428975611636105423794532279202432557355513814998485953488274626359369494395573763244987393265717521081074223353456173616477844810026412261811950009212819239951900963234237356508162,
    467192103610379651415313755657502105811799759166996967195784511524033331019969958116963002171581446455271271792380033419662208776300660468879554749828928790443975680672458015932505466086319649455575379695120741446727096522950854638086038426202120811067898975399874776040242160732552916728367366032744416041993237334030062057592183344486974530⟩,
  ⟨233, 3, 1, 0,
    15691180392016710871150005601173215864595862803436679112950060969864859308064088636145160629036338207796662141006164666293477366939538176099448824386662893177383436112530927247013585960602182021621459964827555066979721691563667725039810216094515700627916778425150862860117445018747901452882785142090540583779565911102742666913998568970206528321617953,
    15676379687364940192070908644871587953896751988930879386409946890821881072255514657598422315598409221589781507497958092962832186499379600976838800636848460688825651370639379488134784546932283937561241521451068801103035182551312100256999098127171855955612962619210193200173592520765896113392686950343239100059780217906970779478591218467118323554321442⟩,
  ⟨234, 3, 1, 0,
    1002753056096903973798562832452355177960209135028295550090693422981331335972471972994463814916389483356746517123678532707336416036897295928228442509023172412995236686030269439742112646188480387866244736182768103526539582631984219891765094476388326695018415115604036691884585753842695674427638224669138515903174998180536475212650982895699451359113775168,
    501139508644455071230574200472836817550808366898831039531346869214664250570378354700792876941530621800755334475442051617147307486545852751171648586802317862273150074387848803308719074336175905882841139331477080933212971620246111511020225662899896555355515565819397907150607499979167592683922166018129662773758945062307800156839017625057686953596586018⟩,
  ⟨235, 3, 1, 0,
    1033598246899317499167705020063428967155172723007192698387021659317845838720992373770121768620884654525965187759749409154854731867528234442055143477422038574713243874305199893112281645322948692058006752720490716966775996128792004041020770008508507882211318313738770634892727230638022347733682651603506654474861343279832683346567182878810913062235734048,
    1034088118843983912175027206030895110555931824922559135314785667867184552515065707818218469722771231812331615276527017693566914647586620306610293383503249411399373223134992770100338711698991920222968459201470085622448973537036690393686534067558062490652150618564710175733709939199485610827129685035897018756003976316302307393276964585214331324282766402⟩,
  ⟨236, 3, 1, 0,
    529720087715654664472020726593592010307057015960853906981581431364600142384006769009600198872950689351570189095602763658400377362692171867098922288372260998558836024450737841219719283104403516579823107533624257052684736811758681524461435410284748698856106572476961917359398749743194667437337298962578783775352673419232137727692800161693776515223841177666,
    1058890084186875476753336007229359639653615104908682731402307872440446827338932236419175853201351497381153032060492751046100017154994972291730993006875252634464103687636189287780729315066018032548352369565210915450033740092497375132416598028055178866290619441322175934570292264694918362193447953306998092168949310001971311660098759451864218979868377875522⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch221_236_checked : radixbatch221_236.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch237_252 : List Certificate := [
  ⟨237, 5, 1, 0,
    562778089012068300196969601871857650462315236456607598835599915425347071153955307311123641173630579762348586374915128523309890248720577202643052136999642601284391753544110366042566992220133450122502164571789808806976480572199360188424196547344770757184095664154811197859676335247250931603146344383009127899894831262337112260381880946294403568826501304386,
    2086241137156683451744982299521730582034194819704130217180920865967999125342189503670264436742210221778194959726150382073966834564583936552462115561899095020872766964172017265268138963917474019700133782050272174594779763379712501191592546493759151288893744075069622147797097379681696166510629913737760794263634732546649204643618697369209197009757076979844⟩,
  ⟨238, 13, 1, 0,
    5259799945173767650109165285070373939117508126483004585950079774022126516829167160170347466571516204856683306023379446274515656513501286440597143961986996859160199471006374037962829901451992092453859101810540329924897352582700737566373376866844211924082810654895168728067952562824041366720436002983733616596704316909112339591839325516300815685786563479046186,
    4404999768804679905331493098797822248635863533919908948044800194779887971294019417740889817440478642495871408702416166717275216052570513205606854872894655105985937970368867922233729173216144139419381390277038438693539963864513779522418096310624039875364684608945906750295403896226640844132108212344287418349247258856148380572888111285786421448413235000874049⟩,
  ⟨239, 5, 1, 0,
    525467342273145747139123229120650678291313566666676357696676080447437215592918894134399826028713181083712177981042976043600589753133332613186886215286298764520930633934817774545001851919157639037802878148974763291184835238937331009163523270650053122490532422177193340108648462433344008648301656516820153426991591740909053139142300071307806607664585151481892,
    2102956162835304350082510740398206521863431751847038490311617869762645910029756433109463009604503640792225265054745449813047144906838934472211089131137532577081144655912233288392111058981708276964470962932810233960364532675900082486955161288988942531847555249762208248049239865381584348365866498849495861143531556630733429796291136827163669390669496023351298⟩,
  ⟨240, 3, 1, 1,
    34155325548675244583574475112526266208098901403027158968760018380174680888240326511865299594056329330144467283161127965346344742868729581320415617218521395283387954870554753609265555219480604748423781141482948575892061585149554400593973291685437777125160397655570728852765489769177522748723714477115114086527454531875942362759668659635833908462252576113494080,
    34714643232539551341415047341902670657937105731434231451712188886275473483629196897644669155954622530085629682334725542776008274256115568108062257301932476598747586592435266356970421312731953468621735345316607831175195744121738394079664930640977994118948198426729526523548388110116451860261478891471757826082380745636842258341753733836259516165429067782292482⟩,
  ⟨241, 11, 1, 0,
    142607468113124170994219499409653268678367626901511322718381913382738390394634269655432072595371380429867642911640314414654316845174599616090823402624192179538951318386980405547653395279945319395128191869274677707094819616743050833949680158682991658621075552971346177962761810227215162865267570949377446940790846252958975329554860007777770860941071555501253431395,
    52802549873930721043711397419882291323110436131230291624700328397102663818123909247347745631208225757802101245652046664211059125902248670150146833968865434453964274172254272773940455309003028805556825353732637551770173629387855389757950509719539033957617613802743479952815081449615259250674290405883318550601187489802194369377806777341563280323500393199713684809⟩,
  ⟨242, 3, 1, 0,
    552084839001376116945450770934405812486048546939918237599799427021584831530048824712190230489382420308370987085166300861759255862194706072638088709469935371778394762766652370883040035160634128329235323062013571377663046614936515733186490819899515339984131181447386275471773543454472693855672352924864830345451811626786128551100949001317832573137017378422692806721,
    1103092487480560316967342677511359998419752814243469593965636180206230033708130193116950059288464252572263845795297941030359300258604438004114212307226728428079747105571257241543746642125260422427565029519630338248362828054286457778364745059735436753112074096484320744371224009901032726421255525889569481612266993567158932589249994495383965314368581831144297792513⟩,
  ⟨243, 5, 1, 0,
    70561901078465205001885860225324651239870748933852418944693813964816748058789343134019221142484354520444686990362798550892355253682219939730156483992997467973712247659778501910752179280366493473262808572894275000445687006368318455207020447088837950935882711004481354653962162027064604366397517762377934978909625257133254922415314746582742093662930567979255100081217,
    54048842286066448915534723613721216944942374075202894769035494189345141874680389143540116371834489885529209025015584168580921497462774724002091695215659662206086146164544490788310400304714449639844449489563754781009477941106432899699500906299182758373496296542034961644536366536420858009748044798132442865765762436362999232325700839051425427349107937879055247934499⟩,
  ⟨244, 3, 1, 0,
    35298992671441870770127838663542131349206002770324712159059888228244906761695731213659626929023149433124251429429134293031148157444285942521103108502197086735491875325998309995481747196191294904789214154433755525416023292419205192779616909664804818839982427546746831033925500086604865789231703179939998642351608863523457204421458681653817713971001497359018419585088,
    17666159955110477281611396876780365103281542454730613520372576102989073934249228256014133407132476934831466889511361916281303503518483599552976925524317825979852573606615357521295157969609670463789714377958994615554410194796047095492651148128322338105941405929101163822653345410552580683156255686860405313791014346197156896980437905394789911404144576875506765432865⟩,
  ⟨245, 3, 1, 0,
    1128998479493221460129216264794043317267706313383312341496632006178958650832325697780294304284362246447823752988933629625503472588627833484696028063247908579895037449741681083283437966592849905404565893032589570751614186183734194416598245018100718159885254472595841447889610594107974656658453919157898187580274753521233284213336499395198496193531588737132435317195840,
    564801656115186748950707559919631473183898467549785756763466268846325128629074537902781472562418025056463948267150450693559330436614787632806370570535506077746022901988752679802481084266919995668984392750286001315527653739610819142959994780519734063402236920622072621523170802339170982550161329329509771051176743508803437952829545492709154237952412071076685199475745⟩,
  ⟨246, 3, 1, 0,
    600030128056402552780757814647475620862656236269077364416130494316588591223055184142398474516182616542196961046099134763454282543506208608521411852830334784094094525688990562264962199669579629407777374957105509618617616011186300180608692197890417037778141743137970295163019689257974222094204262164565766310405231213904320856931089212163633776085606623056605139173409,
    599514094918867392246624776154163873452516526823509815101983204744931513291965120918293792237803134972314498372332154366940580650433206513424142339490196335832160493301074632036558463396547673615834558207310017925097141594470512960595934082549896182427406277750616005933542710681307209634396610734610533340154597600015125009884553387935184146263236924996696200513569⟩,
  ⟨247, 3, 1, 0,
    36995039825479213413842929703734946722915261719835685206248883130541649017544776901155112698670153701015771945416285634321499634560645414327022590968468224946043553973857472125940225632181080048769237869613797217150143620794975656119259795060874922872376837735906495325985137378029837275519740253642704833447952223017071146295001343082703548364789531928582669498418462754,
    18488801051023877797686444251280380839295235826387872860852899919901027337272410962149082803647451452880029002559036041954469420761033452110560397314361225071033070997353725806076395916443962520101303869822844654989636299319280449487590630487526886583867627847708947904191183922657403445847840717355223364464188675358583752689201989010475067503060029136271353777976543233⟩,
  ⟨248, 3, 1, 0,
    19644860765410160101227169611075579902927810608701514835072883676368311509181270458927192706323710372888026846848394223236706675913914107832361433390633680468726486554522666310777008990841452576181408723243026722380138314585297839229661202628531863385204384032707998634393352243815184672073495291352926471524787760395765153598458479389139302291421275975389184906792863744,
    19680405784072591232354290691171029723739539639485459120634649275456497184875740342539183548553993835612829995749631167594304598901585519349331071284621630190422105081773373949388273974490737317311439761677139955407457109391690510515594527258964058767118873717248707960796935469140406481148419624371352647456553157801954584616867317742163581100941302864618903147797021729⟩,
  ⟨249, 3, 1, 0,
    20153295189040634694247125085945503264939397796802677025588927723601090637300779294668083813852448450663080069753851556583134058875706421824640262861094267806235708747916924113439353675046213629150106478079427959582086576723711198329648956855415761482086490092704719579055030948863198168850405423502722688784750101726682790963768332864425931907969320573542663991079410368512,
    38455495873037679035231415078778881950632608797420044634638774107200131987203379574403956669874353854781886388977826880826488148391585636269281167256104987352394398047571610147184596425627497486020966930457135022931755660444854401650725426890033550089652731466577165088933683511259599045633042657378712307416893280176265888468543910538527175957217982821583990339656191311905⟩,
  ⟨250, 7, 1, 0,
    2461797634181536283533054759767736588189126519347628260933053847821052891942975377089555506565757769472045906555268542072752126530229988085549202743927676968667624162710088821894952941461814361782839877510566481013947991493178491955286074081864550731086526880658571497229937562734291599088978845229911802074477681148397500416989048702770516083209073957085825067762947235875878,
    1913919496461394188327523322779422078118854175806495875490134917552967676104440718444319861629104270883583295928594936026478587097475316260881436413828422903579167987590045720620042241093850526350487432852815541028427197801502799556341469652660459755404032573003379680969712503206570459046635234963627002675806662507045040045092739514905342444675474079610341090172516688726214⟩,
  ⟨251, 3, 1, 0,
    19386303500510919567977499201002947001897810248087068264942408019685885017148622102047285803487091426721993423652729806712764672181382629289659846121191268117916720404073680686208449223163136674634607433287628802979991954720354972186801653300720715375699588127328323575083620147910391314233778046042977049489663813613183818536052315007823993338035409259518795458562611165069377,
    19424759555504660001647919611504192913708661968577681607628986628228866423296640054824789677419022329145961405197143059984209473567538291780810376613854062672422494812749555102362831742718476353334966850670722450641918571611050787504141339497562400828768499389391974851544525626647254063296255446268339643782318112814791638964504898106601793588019581424337323940495455739185185⟩,
  ⟨252, 5, 1, 1,
    700350233064336012928143563141796714151030620971698531386782035047943264281901407531770215811195952506714808513792037706766380312999887701713888134511817983394752627584381636117381011236504341291325845612822163611174421514955450963402755842118761635233138349426276763653295608341656813486395676523927383881389317477554684892279814331341459130582708396580370216382460353927253121,
    2522640315699604187634283128926577769136133863870034787758776168884892334328226936327975592088173048654043165904056847307081390928235944913677364011843312363343215787837911145997134617059015227452206399861808119945241172731371695414245092886800729783633390571961751817033340468118513588256441254059760466481556265193883441955416333279996811498967004069558669423655908858463817764⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch237_252_checked : radixbatch237_252.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch253_268 : List Certificate := [
  ⟨253, 3, 1, 0,
    19851574784524345881760464786705712400481902040058524897006534436349031490405762055356862449939495589962132438672898842326967990718159630698813226816713071685201616853055694395923093951867337461660491925974174619468884811581266542941267973135923118202731185956223478293910813317594646776105896746807020316661245624020060829581241144150981099227089611186445711583082040878632567842,
    19890971534122950132372455260071580147604233597748656295178443128079268734567592374909653580917229170793271510841134541118181354673625489395778823027840638417977703630914162952916759792682077821052836698910925522885388212875993133817974806001884966002256503592475192885861724944331880474547543521015150642248546315639070026018142422083026231057898791343495369830145630712421745729⟩,
  ⟨254, 5, 1, 1,
    2541658262667648041408975183842684067678352945554737336980625322991033046527474018071240065993407477897284631506403370040391116023351687265481639512089869728410145972797618647702398818322643263661838078878336074085507042500093817925190588736145308145474999886944589184907338692472455182519479525469643927098186344298272457622390891389836058693008899512900238421880207205647141371971,
    714716611116231642571213736306287671633717835225667344498514319220995869071854760639217759461713655883918291538157318877778652522207364818969236409669540949586955691378655045650059167042436266511095167836772309847311183638884513837356396420366114654526709741866521017418083485511050627614076093585178084562566283099479784828014963216826358223562612017856825294806865936428359091331⟩,
  ⟨255, 3, 1, 0,
    655102573673099941714012325310302877542974231842778079545391548702280699983484941737780537349977783878970151306613283459849378322969167510571280368361294179420187534938684674898457940708377399819111332383656197678343160105937237884562066778771509449560039842903831977759358831031743458345271289104098074808884550109717547388416262526699071631502501813756389220810066613100373608450,
    1310842394553941842619983115091741679064451540642552272121144320566091152765523902576853255824631421240713902400765304715645899145925577201192246064367262604511906285997356353685636807177981384534982482601566515182345546231060093992812378562253369619041777576562635935167795595016397706298882125289547891976201179962427802285293216444861069562135323907501847611398003152364087804994⟩,
  ⟨256, 5, 1, 0,
    731887799668033304046260113779545966594027621999992869701569309365410008196818578393726833032900473583769917101821205231839574722309369944210516508795390488752085086144105553680243182573648282077609644134246672383081784516377495715468222019370479991079022348749326695098555662268252626490480890471871086201531494673363951802092878684902617617315157957907671400165468642446359347069027,
    1323227146693124965768160579832555750294191607404795035095786640697838449448727890509715379853527964604502392047163527673960012422520703411753254113082808080123740415063541241040789410582782155052182496672940264232013213891414945846555656368888787301137828390838437826320968159721848756638157413042980305555649817875295904448041861843214795966492930726658655808915341146685992658372643⟩,
  ⟨257, 5, 1, 0,
    85275930683831797162313152136305914131434956774649338532413085109515056908981423261077935418046855345314448284185318004533467475975671696882081041411450646697922656175980875432485753981626786231413012654753010216172158435501023265842705845204805007083518858607057700587152373574865996550888415795644013746037194614501121005637827259918541860796686009713657110034188476133881290203104386,
    22118127673912841486848254414772430559680091000246028626200835448892490854418063080956546921334479051835408908468830882731489314070297764360569384185188897390267283304344367480240522635751784936188430219401529032692502899576248848724350399107394830050969325883840878635789772147370898543595733732952966775155439770095652679927457819971796703021295090188098847355684501819747028288210945⟩,
  ⟨258, 3, 1, 0,
    42974012197653402076290875539634307089807314441342043041331141853892038187780263328757000931117611623335967403439774251456939585335733850182574903129305855710156708170999332982070046193072939833172682517691520289853390326008446904783590936775015256165804794788823858956391000207771584883303541842614194076187453358443256624575388030148141434021889300236540526818751375437983130066157602,
    21466996021625385997977053521060191537887392021427701470628930083669100938478708703654454223269636276971147609340937522406368849316205011851950172584293588838887820256663577635088590797731815663896798054668404320335567953310023299506278372727773950964803853437521772499047720085018972857873993447012586412837465790224490559584568085237099939915725042283370701208452294163951168530678786⟩,
  ⟨259, 3, 1, 1,
    42631561728990878130674468695841775067236738235458848747577593477900406753535654938449779366024131619658930359984707928512516662144403709004418751963356923161963209770561657262493375315610272039922939719066357954777445174177127608420076155303106763652501300855697552782719063234960559426036047624837721560880924670933060133669609698498332401823010369040790164430548677944911344892647572482,
    43297039221058190205403892892047054289931076503222423787801806018450240702128846473749226997902192354913056138101064256374954726550090622584899114948772650214629106150721674354469163510054845442822309556193808920202612170776992024983132702348206198321286489614416103077842765304306037756040207672141629918424615348073542978534551755288816063804756814924962091645533907311544150429148414978⟩,
  ⟨260, 3, 1, 0,
    22668517016946803065800147481030947342837498578869183026252345597031498507673752724094651402306992600780163447183123538644054436823882270585752111815350201065908835164713338028672588353763137029028394086184153417239753561355681868014248767262034958718379336594096085309396042007809645106747926776611056445456811610777902287793679073903101102071527726700096852707211884772721418000075326497,
    43319136385469793225988058365584560259995576077449243220635862311785094597357393468710932724083215577500329482687090971263252469852601417629297941189674810130634326307847561832281602784333739579362933840468270419118088194806759395496158865086104582318149291222373684000747464003796633622679248353467494907058488504376616623184703089735808122856051652655588355148014708522771467374279327778⟩,
  ⟨261, 3, 1, 0,
    21849664128897150232065262829844370886710969482122386799359870587208343486072006745290795707886912264078281807284530633594910089318858927522347725139930495966299155428003060587272801891537232919113572169129479338327159610320339430428133399398219233279946652234609566962672100330911650886869470729503317961336178299564176765222450409110188217920853343214437388968771643442748345449976730550338,
    21827017160187633084459389193474733977675190813904370903097853168498827809976525168791806308892276241878724948736593891257671890029188308595480637971062271337300109556931391675930220173630319199992583157103290177851138546996460541828932433581719479450066622591556420284050089652038854957067529588727201415551667051947326513485797043705954960526070888512209446248769284508333965851371390371842⟩,
  ⟨262, 3, 1, 0,
    721677692072970630415499549615866834959657188267093806780183362338328301039496746129731030331792076128005890063219341592696157592995234089832747631360299434437124710694908694312123157789560366489434743988933650528501958669613535175865090130434697709810690921768168155301015929897531809041692747628273662136709249241063195277956361824629587818907916708326343359358787759831662848102104687511616,
    1440625675523159096623276404170652922534599879337890680561849254382796093988697975038180838967487697977571812701571037186848654403569568827233333629441536336145006541820003241515362592358277292110757223606234506537798216289051067312628024076908739417120770745261567409183034875500079197357545977182583817610953725662586939132731776363769413577102963948173739224085172584774457885123186350131202⟩,
  ⟨263, 5, 1, 0,
    69236021587379783779829898904574007384997593383174027778938675846190035907269088792288743378215089231424564158182007542285228286811491636619103185750869972791307176278641252178311944990937978994142884322530072559347184571607349770896305717825550937800973547764198747969312279653573844564229424551699512033670467457735279487709058709444547044429907120244128460195899027102814190009736730809307267,
    46188055716565803902420076822962715412181198768408400869481167730410636264173693008752006432186305398019989568382434428937901828274877187304481567203965475126057763116791317360310765390055568059818957975403938722357640913935981423626711777020296398165601215500452374409968352543181716980351251761196355741804438159258450592064180134410858511149518117186501962352518531731582830259115904028705892⟩,
  ⟨264, 3, 1, 0,
    715971180366558422424091231408523428552416682137860138669124045035881417873106365932361604114469230709342236787208498807115927139886947444379781768242863162235929456084207225477132330952503953587269717547522620096748041136431025401503570402197343964961849858062482190020422517550238273943631026592962550589914800874275309226081921680121515714240866332992632763170485836451856931440759467864491010,
    715228379087871924199171734553962702658762337440647073732143572849954044892472482729133282760452465952334864317687905334424023936962838844819041095086521534661397520535918009191325144172560913407553202759304138986460490774862151846817221796821192102692883855680731187326014553356758757197702367615979690284882290592682813397385585386067995436038364730659553238129090058662141361057527162134923266⟩,
  ⟨265, 5, 1, 0,
    47295849487592385190968225292833309770395398951717903730654051141364410951735284036967465709232894352225331050234499784151425786591714047341962881379632712533147192108226507095347594035151990714597623315747357325251331575139575777093617270676359690935174013254450245878748682604339177618778309529265721328250620302201982711088156697461836768296508992998465102304529922879443124532450742896146024483,
    70807559692731504753648549535535528106761552251284383676881732320218093089971210484866870464518078464064957261703924600241758421609030181767711796673431381268715036894581223289778801686446484841475498885640300006350154952464233474084499011587067456233977554533315334199730058154091220515887333705087657333588439044643212112862776292977405043611802811337491080813443515850434513321332905625258036260⟩,
  ⟨266, 3, 1, 0,
    755325148367517884017344668247123111397658489415075977683200019553388524271175689890756989501740306169173901215303562320860416921257190882390037223724435699601934185832437371588879605679044008743972665291020937544052940826173990286479681424002581786529340379385609548722538078545761084393956992446374240490262965490664477745352213421010870796329872434325207182104952142964793290829908796990151524352,
    1511322177278105217335756696501435796025682067725434017866117313325113232826871779375293587892634158267929730063518706905099446965510014219826863134362777631205741213028167086293923571351653839605390635801172354448963490565676931374200064611181011158304584065137584233167135706785982998427484759311234019687772973469829754420614808931877159651009943353938415931141726943025505883177640612958182604801⟩,
  ⟨267, 5, 1, 0,
    95213320895213546820242302426872013492773109827417219990911214197888294646186599679557759981467996586921060186666781506651653691665817479446271218559556500368024566346811346107607100692490974353120476909693515225177500982208261734093908868429971755102106078099194613984383837878978175978387153136527345784026910372161310019659233618482464988280383752649357479667337908397966482515327427972860227911808,
    71042223316365248300781892000620698435744370013293693077394574541536404572602744379075362984707533279278626602788593378099849203925643616360401345651719915428244933856034746914502409121924831900630418764064854174325233683678654951786579734855792917372228172231836479954704735031272482933457283213224777048388612202983579030980126285513718308936348124319490731771800143474510788171928716671658385018978⟩,
  ⟨268, 3, 1, 0,
    1547593885807538274254641096526899656906016217669021853355459974585438391387598593260989651182030318750376815478310826923556792811507299414483713726137741915992844429819265447288786424145652519912311786330466870965440596838410161058472590645979019337615666408528112182416134537387186763657477086165441958575479557368027312354782313007588926479472414151376163075725757076825404428417621437135946403349506,
    773430064621571689801094885691539384627061033174919120323352821980290514058806316420784534325983186624945907840065463775431474417911625373590453393880418932891441576027192274602130233563320813301014694668669568315281369246752393024257278057578696333880124782375847110132176737403494160390387667117859470025733229183792253976527705321993803982543793224124835148304129858522772012841826822050194417321985⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch253_268_checked : radixbatch253_268.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch269_284 : List Certificate := [
  ⟨269, 7, 1, 0,
    120865397321095215010125712343292836485839738904639837439625150330694120237455827794719955985256384460976206574991410224934939827347571428276009924968054206184236942204188977291000065955187262794738787274476056034415608759464878276553205511932425731582864129671662216622507063106277225996006510488985907237321045408493469215275056359097982431018669108294897867979998574805937329930713285406236178092496002,
    24842801163835170492023571566426672452103311319493322146601375714976906587532163656965253668527051074301564340781453297661062230541793089594779784560470722589410882156721056800154340851894556778386384219888934086456950749095923732542251805675239024729353989392598220712536160357547206344155211454233009181152965091086780517235720391743236532538042688495341107825128427781583086919899296415320095955387460⟩,
  ⟨270, 3, 1, 0,
    768016720023837803777075120724304063610334259871876880828532139582845373386824263429868183552445583062282390625273752067548922075891034751452866905479140362477000449967808060930142317733067436754790459617161088110070819992267285028559919553492965663711170524970366647117150724028847407740749423987268272975649208655551976258214197476610080823332982516166647406844450988053346178373233411927738815225005056,
    1537487994951411259654918775298882326074045889012275472215304016662577322254632066734524163998993447448538750372385429929892623811179933279188227641184957348565892474552166492347239053044317149595871472738653657205455991432804599271402047148532498631463123468648013356786279132852873879479468590410482359019131821423590581174827352691020596433218786723699941164193145985654591342430223828450907148267847745⟩,
  ⟨271, 3, 1, 0,
    49918063458417461199451802186782522778769992133064704061441950498372064873079334573895832648578174060010854196171704707924444404763481587182845845601138541736101286270921289598649462537643110586174292361066582082730032587442411078281773478807243626045373878653943672840928931088525985326082962568245207349183841472481096782154562336453480003587575964798430573063217636740275690773483955330836541050335527938,
    26159724342630379813149878472587954657785832489455520243436174167212079241404164535865171640934856392369922109594129004827679354125350564906848858967324349564886654626299863169900682073712552348111018929499726588567551416821842490611884539008348971081190365270541839352191920564163767336304041370218364333071695304300979375104721029022939747774410951184635733579859567568988596455811219781251754776873437249⟩,
  ⟨272, 3, 1, 0,
    811024952491784484772725983942853849783508877690614812374256303767769343886437490299773255750635251657795562121305919773603158597668356913345589053760887075515704630143674494341205339822695205333742005035291374021400380099802992436440709701344633535907232717360674052529349404457282702120629506487570715333107457775220831105829583558042215906875067624645987294598449117470399382181648973872163170197522383905,
    812561619473243840458179595027130202987626215203149324511176980079976076262238065411453390127156211849514553095669623313323847482478886040025550384374609327707889715723032374237725086676583154794789666102539641139744788452824366915699470507086159683993124975058401188196402639122647309323881851649690969336107425843281763979654721183571010129882268941396392597059646504216697943119359030628365243439753758721⟩,
  ⟨273, 3, 1, 0,
    811000204950498504799716859759631048387731083983412716544264238793545418268502070997475774451132601130512124063359086093578794186130485211613981094180112252738168101569355229519974910391096436164584628299259561728003671634813934402940930651538551377276973795448600016407354177620794040870839449622810429217454112501775435507145210586534471146659897914421434035691327897638191573809671758839446772136347240450,
    1623536300454872600138612808881879106400651439968560426453171427324824761872089832965114730428316526058785105428791569565932859510113216605732188766241295953517030674291606690092509774999983159912429156896378450013069954588485203929071404505240899381163992211630147162881079218588239557910693911473142017407145943023324735773816919320763597380632499873648205476510830639684696167628077033423866422319919400993⟩,
  ⟨274, 3, 1, 0,
    25166371859059102530896967705883526453654996674226053470931057737542720742128436765877253158793236246759425545361264259205224655466197617199309840695878853072493780415687699526988314377040383324919276614768860240364940056934519488008208320454278372059005911162434910867773322316171270869119735521392801893509479042802300663368374035791707720199727885935349521558554256450436281718274213374975920247946583541792,
    25214010011967433340382526484631133316683751558718111573959108601787452108729097232001092651294409305877661839873269657514080577821880233753716359875084231149412976154468164002521980042010519977369265580900557251919837637156674790032297919276028901223024071919467011505344756068194202563368862642250319553783223223158434025333705081726450736155752040941057715824250670429008940705596053536465443098386927519809⟩,
  ⟨275, 3, 1, 0,
    1660879194577620020144026247774718456219490361600553055944265626992277870258938536971243392458121296481808311266485421586178710494267465254379904427805889180601801193358796838337603487708569324021493606534709745246148353653089609170320506153194151979927980353134924451274814381588547858398828822597764098402619146198436601184510405983604687416060777505856337538936494656048999023593588796247445211396619581293633,
    831225986413178243739340123549066792556809074236107792154666982959011346037777995202387187953008414578053581395023546036344098166781839969570434499667855245463062533507559014923811080991526996541244334177027221406329592479358385240225363811793761329547371724355587100459013376342231640390558317496603589135934149216592442956390003779447324545323917087146886888170798767191248656856370398877559655168728272765953⟩,
  ⟨276, 7, 1, 1,
    1676634866822973915415093108160153252587561866021572932113571370463901608730225295224551027902416197118304660495655589527580017977577133099312140153850271148934630161468785118227021479537320265020572465912149950316137477529359697775056860172016814316659187755927680715007598540301605933633171951385216632946157449995700935688258999837499525166935128946897082599373786684776065978699554972635158121239848103211800578,
    4150415281168854071100336961722580622932949022223681048580515276447500853163054863421671453280540477123571063494131262642678087726503084235129732562234976220073908667875579639405068859133238624262598993570123104098467892146445328826103747160474334148408770295989740332755741486363720917828461899422934491731187234975149414972718038267813327870122278062639105462594753125059410865710168890773367032584035518781659301⟩,
  ⟨277, 3, 1, 0,
    27213481642494379026927698988137216278364338864369543025009957519499843936426829364857737933457582880141541778963128815783507191205478986753770272166239707111875069775272481568769417134431523161709910370979476190762688019523859121100270176130778071431007108255684836803508030902561002019328359424429949992032643423599139812284469640490082379300300552610776724949023323200981279403823957238886349237478523247204040737,
    27265043630207950042531840873061568647739323129205166173081262053245295718697731156967476071537574995028366833712565114264314859988956474822702386244243131426193892617579212356583418049534568715755662743997062423507603970632749463267052793613259478597603289213495476592279981057754737491227403887174347949259009292759961311641239817700829757779949280192913998442527163211941226210894009294450753825711777742993818657⟩,
  ⟨278, 7, 1, 0,
    83366118856766384603146192824564570545778184071483499703962271321074388753542874329433518596381333376731399555350461228707116811973583210464099642229595498100746294721093189833202548620860469896386612874857448877241013997034109000532050911939085203123263226027924911310780408010772160033382558262991506669566516514731531858591838554857802626364083247909510438437323655372228442865237916263857574848034049316742006916,
    107275561348917292432247656363059639803686445585596671745890102115234026880727268228838258334517416810233305904159543873685947308319120415179999714956134303870835151836470503561297896869641634816399971958812625450727017411224164695176262065674073297854471875125835630309688414212780550743155465347806808415461318957712402023781984554297834170292783530863069334230830614188640222742277892819942791617454156567996893314⟩,
  ⟨279, 3, 1, 0,
    844393412148313026437403186104384727302982944200516077193136238133335499828544296000707131811492224235673442076624215890287225457292552419408870518383967619449267975559057937968643738810436333634632587208635044388694449943686888443230154492229570271758629507823669626656458557136854747088194963373178326276628114752746985650599810394292099574991095919142620027807223005608588529548906310783759175183121762945564936258,
    1689608202917495124567681967152875456489821821143504613629613733504931944254005595081072355956059148055621691789666059774728882483243194352493233195942194678475202109414236489715687590866558921907970262913976532190865971850625908924206800276110335905295919411952595756099229208466146806431113001536372177641498011089520697176300203902486139188473797097815482411673087394640078422734492631673554196545921025990247613442⟩,
  ⟨280, 5, 1, 0,
    891757756147615287544956377051353983674741978381236068904389001675057763033326948632476002464659699324643762775461882668403907777062743589342778339820891795759088393975123138032186810200522296439321809437654501633106128561897833291709980775744645673097953217924227877017792383522975851595586762731385840435071970961536470907474990078836085414828224880962679259322470860518859443145020912118038407188029615380475355955202,
    1732692853668297699957070603383039105699628099025211917401823787051460657382266905088737428033863701884571106040198558843164013558424939452815632215119719801274919826966858805049315396838888419330624763011996508406855119106690985060096095537506842806918456993132495589078663706820166276535673645250037922250115708494655520177201206718963811276127653361116213921446847720226619337897698787400784078161851259219255079505028⟩,
  ⟨281, 3, 1, 0,
    55393790964277966506809244688533312139164540565279218684697564555248263344893343553833732472423555209624009312098934191667832342606071365217857475422570101476770750794203069063541967889138150089740153626054489603553852697674415451798712256966229021520644739783064616032374365350885463365264364520809584371863667124828211178294090036249145373174147066725447034823930226470185156944867020370003595396600368857700395229677570,
    27723124427022009705976522710886275348907003838045944605762035322983066967577704020465723248203226543334038247712720629450159107616044634364120634486072562374735060171032917163548897599845590290484485587172847728592625103422936686742940483745216597350765136505092508641338382011854097582882537236741052896728005645180609078042566854944282993693648742412467879158095575232019080043488290193496064270069156149932572865986562⟩,
  ⟨282, 5, 1, 0,
    112435068541810119114950440083803635076576184326042405068931659258210342814975976814896853873206718793683569702515373145669230378834272242694756843139637335964796314618070922056026179092496332706474304215103235265149792215755971053914811733665567965232940788838281792040694485905774474539464356386081176240319063448674551024251870191694924904207231640220122051459958437760465367044415182143591806936964467286783784897217666,
    83928426935676642975234557499730288993423719952125222092095089245030358061003589510749107934840569990900335463432269807987440564447677463168107463142910399787399864900386925870698286996524455164144590275097422916695218289721549988726066863516495169135437096926307080362998252705111462434025350577740337857089217738366097493231872748164746876983764520836367790059491371903766481067740184419612183683472315534227247795799107⟩,
  ⟨283, 3, 1, 0,
    913079669852369800629007976508533148541070221951541750786751749702833004574263168885820032674478120018790835477546180761544025042996231494967399409308834584779434276321047198290868521834992660699794216837619152524288362780497746197543851000137478379980478342068710597805858626927043070153352485933282469988172579196274935769209703451003124930639719232129996297069206883812189029113223799753403273500136872712337578698803234,
    1827886171956309396417812769749001907370159445097888962779625800945867734501915166069467896915114538417328659174586205243318185213341413835748276744067702679570006824989232636178681352641133394810308609489602079359571471812630291045324168731650187251123348169863041701112421217915927496919551789731712557263056884344237167852199517874449719381410890408116093183091317599120071216541597874610565770161095450358712606583194626⟩,
  ⟨284, 7, 1, 0,
    2806804305241273549183910944272372928514348043071324280150191141634671596705612116511398699872012065936824788167015615830771636241313976086797413121203739746974256329348583310088830077666067839035735417653709136133540268440923748378626313074517309093784143391117496915568379027707796703674604903030756473019633443082328694417546461021669792206734078808881442915860575648578210803834834101619604998724175971438928022506498490406,
    3741018942432263841955107014980866615785300776919436166732620804352208135576013598962479697560544081005921517240241961108260050532633558512463813379605752762409138322550531708112257107312713924359060566973816565902195872153137804112890209133484145122748877901715154793326783005241858619652020559357129050493472145885102057638037218777774896313616723003072429686624060806810424572382303267696722387251153881767311824503779230885⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch269_284_checked : radixbatch269_284.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch285_300 : List Certificate := [
  ⟨285, 3, 1, 1,
    59839478565556448589805702090914638053589995035514084978077060346623642759380124354419708791071885473750885965728426269872071423851008315257256471185855978490410000344013754306195598452264472618806712436426573110193173531037240938623554563812209826817709589629436454385753719190244851861233010247958962531686882739701236799215694476171950781632423216491255428939871798485127554290674914724008230059129637407187030215390317838402,
    58056292552599324463743365195107377672858349877765471222360241786585223690214507934347693834331808777705403544656947475293243819533139252410711150926141157436821104490027591778765854396787099164885523438070139707582572441655616472455815522835277555207207713236784966475529986514392442736044199941644171228193729817138458855317127766616117286044732792362372004129469303441729799593779796449736832547304160371299091860946223630338⟩,
  ⟨286, 3, 1, 1,
    1858680602223372022004073754201254835843607141248469303732310766845447171575859620173824725597357156162662495752112101578836289638903478624977347499500910650940299140426187994229844416701804942348034246198776784811597636947032464946543979093700905323992451055605880614717629877611913576249681036371140090593131751486841838798942318164584717689221204329107799480129380650244740312122765272626490843014278052860874685586390208512000,
    988314748912257981905021295677275417514005529135728962144928327918133947114482682495815993100028856920575592739026640279225391907587839095138218160418189445831479100044873599113831743515671643342533864116408142869868888142775690627152650160623917481348739674878353717165459496766795191926005918276771910091488378932386561194443880531447984095229701882633843244615548540810660035049951858467827876139662556849526993883180535121954⟩,
  ⟨287, 3, 1, 0,
    60378033816387584716049221746560631376357694570480035183982607338042355798684173247550789817625709524492497980368306923931603905770120059863831353173414166211211941011029888170825011898049184408886103113571213597944617477337140824160920476023824279763544459714089467962434166080616659994292783034063397860139588712457243475183978010523485348643605024995407728561528285344124823746124652139671527835358594657576264124412757762180098,
    60405291132685573116025412381030939073630718165499403503678421170758917354922172814282960641220885048188307402676012333944165309147739010132091182408801772125359674923295500552365437384210880913039405843867579073468829021453493078229668645503446187720213039262160155885289015386271440492298593301012886429519937669309446112706518397217282533181283514179031419074878449313805350798784738729155745887028367719981838264766453017215010⟩,
  ⟨288, 3, 1, 0,
    959245003087437690495003809352047592492040861953048151447026948691791644985796575691536284227128287360650136419091108905560962330200931294019118664239750181391222944208740748109038264274924074030330285064295548259092458735962289338321054898993709441097235118714220768554928603149306170653740665925310278232118404522923766030267842931502853477696323472870922263574236409978970217477060485906251467902147876053566136394886346178592,
    1914864199480528697447208617561102266371863016509821998052177883877028174448478772058941385850205572785048467250289553203528782082812051851411280144709417838530426103961145117092743327361245964033392811506724487740721441923123724787075857837203972313251285757102798326813732376533833323038844840168347442662024474081785260224504533657723799602998487506409523000712302910672243332153099413670029107704213645863631879799051697260546⟩,
  ⟨289, 5, 1, 0,
    953515005421596398953875404278860237425476675393202583449884495762242682979795415401103160017806728222880515376437514195528036224991553703080200392327775755620840179080653072868978990051719057878328113124188358727929842855173492869784013115943167843568832059316619727506817201654743436944680732353318515014545820761462512895905612927648728428080190072137666226097826414220657480526124768090096242390226938828122469464567488828246113,
    3805617777474109658492221652216157534262505497647826559512539630356943268230501210536350790170716291409929694171112820089231391565595463528920019854113834836273271376210374856545729521850350487007848429318067577803829185087028071040478017148420797019177082255994087998904707588530339532380455761168217640389813057182813408185523384865478332636312554885555288661409608095363869427244242982335615840069193353621188319876528693844117634⟩,
  ⟨290, 3, 1, 0,
    1005843115331462809343638294354742155905416356568427684519021902046064903151010082452385501594840889096887146844800430606433006530232371472328254632185221627335176911677733639047369957083324746328827689376092249073038696538496458229527402573562406000800001134475700653055488206911901333071441285861494940475391039184207330887651964118722478048448618107200747467972067267030086067472238052842329483247827176963200409159820725293601032226,
    1004891487197204140118002040003733507035779601275921460447922620844721308275302837487787042556347614943051185892701684408012996299510457015159457602693133990154675948647017313172654771054752451976443191668760219906605364163027995345085221188166513138868072848462771392475954896931436390067473817174130793424589388821016185294719069856897832584785403280780164225778136524290569823039969483169319913327473853440913178622116784418413641762⟩,
  ⟨291, 7, 1, 0,
    98328263612046181545323880352187461372222707647840699132711960078954061400144048850858062448190943447272116754751463776257420909445210851353349258262456542023130234973895883286808840315765508483951169717263047009858025309020980288168623056124022388445895019401529199813905104130642546623117986987385811832829074887700339495995431568553440892083320663541476832231080739849795228400607283202304803555242000693057138409898425869883989494947,
    126741737093774386777016880025627808646813971877343882013745061858417730926153692718790498937111445596488267848743704775750016979979565152711707487274556793640707270935321084997679519662820274659193733068590087904998986522898566837993961968008627569374451951951601823468655188215233408928435082362947698284235590863600248141004522262554612680211485336696101471696320582595235197444533166577267175191362572743309112203628002837392463659105⟩,
  ⟨292, 3, 1, 0,
    64284534102136258907330000079827676859356860917182991239974269150811149192310702035616614462117174171100295467714850294264436299937588354229585531597861185749723140678836156024071369045339262372653509720726178667727708071327245791877625241059873666890448988141945522596081359042240568252783550583084297679473169664221120881618634399153667929514527598439556768703735731029767463641596142748529654316847297642371640054449471882790105547777,
    32156497821076632595613670663619265594476596115951949466574850489332302083989852654196473763912621371061590946988811020712625080458269966045623745126946674655173485847420563795382234416802516862914017732678714549404486846744774358588985467410706643674124336989230019277002793066304315323161553266335474452739504221450600779976941921751673020876072121473126344528520326414572170834062001999828228545390864673465125016000483122689776617505⟩,
  ⟨293, 5, 1, 1,
    99785568722862818869131439681291612067112827597141940780293852232162527058381555578854987908146985134455564997126676469097720124803861078512093737446627263118751005806580325775554602445567214028231809789258789742148107315667353011484870904914552390168215184326103691232468376591134548724691670669014339287265068111001639524111452153459261696727333873751942851722900333188460515852511633408450685333699605460491766875087489655165592681942049,
    33025666359147152142492261545529689873155467659397767525165003416984864830947273471895623577706667454565537239701929578755362097003993508541849656068312303459993284429192960383834086431730527703019260305490312677185525841871287361512418974520969051855910965240083488549699030433442419834696504203648600384846828159167707320014126915168312680447549104567157462623933688910633417364642714967814364831828767223678255823848644014105594030985284⟩,
  ⟨294, 5, 1, 0,
    4118247538049444492080181841723981210262841966634517016380568984668626616904525043073742834736357427233902965293001271446204287611840393201572753285234206739865964753579527231806425072366096388315448825813460738697833796929905737650103577388461958910593038109652045369477485225076750773729495486222314480060322110566179077649673550448447197406741343100738801428666242790663230574906383081819535451439716975212543683879548492760967334227674208,
    1148535552258702140806615109166269634380596930257825685458586124625434958479662201286139253907494575539194496350177887423768390370922488754850943307515880157406682505283333885015898857957947545853153981075740871854164563153633544404296152402767518915767440890131511298640425314859028381015429997529635916210931817497494606383325232993630042341655154980222148685335005962182403341460242328024614673549021646524928159603222079611430729229041667⟩,
  ⟨295, 5, 1, 1,
    132772766748671433755471496873327794714398826687970372257121431419892939817936696909844097652957981680081806488635315005343623331308372725956508763453451435632055032015812238602606384430663827338964359391690994040348793441988742459761774632390878028201912874302821767634996073541116219995761484291270876771255081876035902560680734390005910924658019882132716326044634289938924828784039821120528582282268923538248216936452221118870761298812995713,
    101159709662356260645112453895281016750053067531609228054434640765517635789310791701181216213472268298123033254099624044738783596919831396070263666048757706880207292810431227420619885323809165219600181407628189416624953739952024181816884987854507263732127925654061672104293450061680234152202161016062878397180697300886602232817996048572848063371875292969133204221935957355556614561352789575466420693356951867688713112624120077527192035227896898⟩,
  ⟨296, 5, 1, 0,
    65332743475493786484902973367215187191550016150808682089615181803471222631507834260372232057600387375542703737076729850530777998773269704988861433296366460144952452648146157179164887412646674967291213178975463003911895330799655690274831814119577322802772990253570424403966407585862326058424825199816340454338797916534644574902378586376982696082639042293666221757025217747680923757180105629033343479288842326939735518661238467434802864418029635,
    98127161960239857242630286505169621253570494192823706265975685324188915230625638430945512849116496289095150407897632391632948297414871498335511423339765662330484628013707552803666232720435307194947883138710496549076644480934002455404539143987152565651471749113233486355126360104591332644513500599119442027890896136381837490982169341530379251131668470993841334331620666036680326528956311603709334968062359590782939330089596271918202072269456483⟩,
  ⟨297, 3, 1, 1,
    35541471950427080388795537691477661790292423574550167593078363089225187345816954501906019370465429519779446266492176945166490082852171704733915043394726060482663490921494543929425169960003519436257870454208020320843929106720853704173109469670835570787971843614210879642962451112858923906577232233511591483594297583354403655640812120151087487693640747077305564948497991628277455990774257922600122554684590295032548428092739720496141215824993060929,
    68990253530753397720825154125558483021654111292135977565941092450593891090150746211438649635430402095585821542731642586829717108692846748813083313167971000836905377212855349827977313406035301192317366221780197656099802679008741187541773295155766347308922502503461864847725568606076841545491321103083708564892880222033722033391441359979945282717381040935842720268180601888031583384354965195901508986694454920693207965498449376331266219717432442881⟩,
  ⟨298, 11, 1, 0,
    10980228309944514310760735548560618553665254064539299728598269065723830289640711251872982780981202916490197405205144444214731591681080770370098594949499009321448292939286099576120434310179156614156331043812620346533701023016890162249285006294890491223274033457034297885832495839160862174739921610490863723997642965165479290611900271256246251623857851710394641653698129354883936309132272379146233291008349501116929864942211722236894758206910348109857,
    6599258264006640344651309973000006041684439226278012215407045242380241575484073543273802310717114605573214489983454324707152111289848795729228433081919849120804492152986842216252279406477598722226649298665550142467800390563632999229199606633941652662486456769599025452864042772246439849289965723693443901914870302030939672558060749331400633935597014492503815841809937873639063975113914536739694726796453084852623277495850871586033262424412089723143⟩,
  ⟨299, 3, 1, 0,
    69611134615592472769754673269358214178461840982313471831859355425087154038877884908837334801271122241310681439864326473964865743931545646271697476283950375634262304934250598822885098515682394880175085125382931269223857209734722965075065246919559479662099456720063740697421635909140737571417376903227236629383696898590441807382322033356884942916116915113295188690719936300442166363671707943192288883480867232918129647504986628682287809073896111472672,
    36395510543972783782870323960168294980918538023935502677621090783504891540212029350452059275914523755290909135022492630006112867690356288343252050527925531803898138969742176873176608560164963339558975115138267187127399134732099212327174269028565921205990303336340752005735232326391305030954830840677557208467672941341999307405900936269586293656230251932900693279011251445799388999126032056405927108545170939052161605163327668883166140125392691857409⟩,
  ⟨300, 5, 1, 0,
    1198875489332707222146854027285227209672828753392663338902724267484283978484666984193260303665928624799661131679590587210908825159842553061116242737289816119398973810604322664699800603841310885890401041972616283706325982049180286840919494714273867277190712559576094374687124303466815080734654736515428628990200713278984361784561044057230543772460660600141957163639118762528783342188063589924859305074449465686430794105950851997242533359374250468804736,
    4454045325806323879788439300216431203257124965546033340328501963496128836788403904904982251515007322114196253450832111007724667324726439660021113382801217615178899916905561621485529549731119361169762067809390703572952035692809331752792807149807632852354182052060669518709603571760978827489181550693347480929396768126926273192511911670553826252612795796579931121684523583340465763965703875938461128161473663077730895689424530010951028135445743249917058⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch285_300_checked : radixbatch285_300.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch301_316 : List Certificate := [
  ⟨301, 3, 1, 0,
    36241458254296078422030903294223734945768735089158422451998842091437052248945954475746468573574249970684200881803319107365844380845767016587228347880602162302339490571993099152506715467089416629607969527398799802267742714211516607179493605528904667693659648895907831296181830075505264931140257221642556550887475716622909904540129981397597536936057591209980906153622610783644763127497127823984775167037741605497811810681567436065898115260289131935237122,
    36207173250081862222748231549385765877414643347843145549646056352663479813633071429366084525933492612830774363439941241593150030387241010042143684502185267894823655317038422820754874695990945537328178482129226389288482075623873707895026789665818093075854359569125697302974828313536105776598667520868440055157417517939320150099793036222171068090744351817285823417689865054677229289206214957405263660734691869396735674320187508856999301119332133526079553⟩,
  ⟨302, 5, 1, 1,
    2387373122713999677696295455492276633482259606339881531176854767048293327613292165630888348559316932071084130696000412838112101196318255928313598253161057654527497696195326354767571786536007088680995743380441869217816544361554450748582794592910212885729038431318999356707238425648691260550881356788389705411833363397048814247413363568670558687218052469354032845366895830565346671919945038624813944986842241801651573921258810359347136550396665397478787104,
    3472463365762158974042053678270863035782374414330529914331439769867555423552230852244052193095649378092103406142446457559025739613961449391811318577736416551698859968916264131488262697624090978796009461831781111277495466785872724532661707614822592801060451160610158390287900100400643205321179544523529548535078498196474887731074003305921574604097814726734624574557553908304566496973590182789942605879897093297520239025089668707342081058563959712462803010⟩,
  ⟨303, 3, 1, 0,
    1194801326281627111264437445775528032427807219438931431152702316809046749191313377149326324374960706122400777549849359494481604846851989049183416475171246215050399903566374181092287120721625096139528373708806833451684812695929370414530914029820900292842226373407477713657667906997883250273603749377102580380998135398350220249778081766743873043224006225965620601351977694778608097492640387013207781308053213309192411276465164522211231538973013770940449858,
    1193668882040569330301530017635375835505759999643288269976275292448165638417303207073899737506551298455259964920239752835969358939556085475535050240595090247406064227377578441966558555578060174464596471224741635036873669023957780289822078854878871076600918559938864050164025732183436545737813460448526873442258979824488918413796447266817512312278583031495609911293913601635913527227352332504161817080482585578066884385026829797356913989092244164473552961⟩,
  ⟨304, 7, 1, 1,
    2444640379650740449007318082269821480404346179183231079237808752686275296687163561682287179389593467486469863068094708494778016645438723232967150327114695298779587867118232714728003939637286133787816470039817780918954247989880232667944120943072360572073378168661147749098380414129271972008023745937534936032709241917384878045302180528051408251967645869611919356303019409870419770321561826217585783821445515871398600273376760649929523943569781090691972138179,
    5926291842691844631319436566866706917201225502466094932247992938782727034050754922923726943534200942380190240542977936120617032352706357533248015741509548060945562569118767351864030809699113507995399127870897719668562959295709056292304924370856143440363136183152513346162121935719101295142744176987918779447333510961422780027422541477570942256129219482121658878084214753432277416483260224382770511518563278064040950062783147583904040849534060895042200994948⟩,
  ⟨305, 3, 1, 0,
    38001855372262993509373475024594344519483864761160744275801590604102842475459678385950589205296411221313074460681709055185934721426146498781280476261923856715011148486695568023912937282296401392743443810040315830112363332117385523710470378821783084708253651961198170406564436301273863525386540401922308439021732948802715168749061780776314123201038657416349629827761509318604125683621193648993918664264734455377122687357187384717781119317958306821073587471393,
    75929665839925060752329487351400873325648309496971385650336429788852544401166212850391626652517831480529736942937124705248811720110144560815427096564128215234878392801679843721554320172957924174902331373872933655900804188610512836533006928399840635086777159510979317832224040268281793218663887981271711299557761877299440496602640673992805889799552406435942458832588735030571495793866658774505919351701290239699169535291043476590348154814371904756392937979938⟩,
  ⟨306, 13, 1, 0,
    7362919334079754841468596783690826928934869740174089147439272370589960332145707216026427617851544855220827705833752565005525757510955856685526376923148481966435221047556222453241189179939068343427062349868882612896253149298988582809139355174425057478055591024411580275321977527023186357221598361824529266336007962321211337639229596499552201411750395425660848740574601560337658708558962392623199160289978478028320457052070449317925002603168725845564431605476613,
    12178308791044345822316608002772863540249167457591929694108765036930594046420267796053758213248471665671746531219884252591554454809260846581620254609116995338922809420372615682173556125584415364820877305056228257332294244902309378419834023789098454621545008249036757220725242128021342895092574414351773666904368813951905844622909820685507970106362325918680048814554945595643469818540451986370866347306967725311774809401610820615979838105290964356684597041698859⟩,
  ⟨307, 3, 1, 0,
    37697983146117304237573518241560852631956076819728323705408298234124914197353759244776733380793560765994450187311425515269797450963450461471061367366085426532424485691913910438001601228022372867182325461223389259298624057463495479715869101749660953707722882761637207188490330693072941805279169339778653091831407511023688456998883414402068273614089652918038968268069931838007484055863301527481330736245637010802015325916855440745361213268845213047747969950973985,
    75360262950746857538447534806837544354701769637735842043742402974573390182419982833498664662363788865240724550011112787088634779539501211086666096300244027091159749664175648728154406504048175263897348249071877861625776298301142762766720344593425185096858722074194476388488148912202630529562361120125460590590346063960425920127521922928544440810179102051518372302157960563681472818685401309934918016131081621666470097459841101536443573673718155943102969718767682⟩,
  ⟨308, 5, 1, 0,
    114160449148768185870484585848822203762854269008808160066963493842813078854254880073164160490146467908692618668004093016564621873648338763388103043470878235062950683046487100696300348767614248163415827847078786059355630431918593209953985567498525209472949945070344630994842131768987122533354300337143850476279811976058247979579156206066351144122994308829600344218990453702604386498691949986474633069435992933102693480065365742005434913029444672777743837777988611,
    38874823921701887224046018070945185380564816466168377124149834133275273343161417702727974584953073918844614932974914236641330086086138741171283825577003934334311503662100639288175927261261774516106451684740414476990627843793529201116190267589306396955044821228592699161621524657767998840636269833180645348346782928275494605099207335443151369681886858331023568162990117113926837815393629188613199407564155505670698124033573518189078830774266634540659505575857188⟩,
  ⟨309, 3, 1, 0,
    78410478511042852847665743504294577348886450396552861591927425969975943304436507122025393060348468215861660476787811144352196509122586149691714438079558960095930528777352279283757064486837859468970283290422328620240252860792533695566380168741503529994260844363805107677631140097138522439095889664340516008565887655365348693603855471517041765344580015510492770780718463585062915734006180314623443988762381424451165626755430413847284555527963802420819523977699459138,
    41051812801885749272561132229398719220626618160005590550877761986721685513278887530279495602606716919150803395469031607556029400715746404503752801047427822535467586696449352757177020789477253093787644359714222947175272826117633323365601240951982304091257714207706648636643426646572766075414300054947662742212023752318929926893822306738539264838107074370955198360297420580523879740953726524777916059332069684669537361531245535573068704708352802651100590929651697730⟩,
  ⟨310, 3, 1, 0,
    78411653122717236380388429036776187579326623840857598030879036985804490544624926185397550059138656248067518166476368417194396563971180330719289416926044771786029517341529649436703188096505455860564699038299341495740509949820141900802121571129440177312332770029366239164179539811112716587514192997223841560726268652030449571421977240469313140940073270270650262857951131997442596526229244282956881222907904129219797344531163981551693558157388456284063865279803850752,
    40975311259904560975194037118737312362934924183992373234436405542818323615038989432948002996064085457388890849835038736138067796425374408510607119305130220494690390900479182806941445465927269901902034109304363068792435906313805282475868397771863848170360495705773511680765093117099391564864257514305372755235380745132490553241380432112376945774337327170131782906106524072745417313574290863484096886099854902007870313546676968558487592416132379496468722775796809762⟩,
  ⟨311, 3, 1, 0,
    2470645635712950535920349034093685288963566435609555918316390764863615309587920047791758741771450813162650080087151377690158826866692706426806501836673272077325529607800946537539865413807366081669367032752972361402323307747507761002172605621772366458283042413237812127988427594671585386274966589224485915195265035956480780758127490041675378409174293815871493263641020415011087667292492645315597640203994162461099579068846070179529778605401985041407744260980342818881,
    2468198802287468307150579514361602762677478521896146448967764044501933880990261812574865624477646594584371400031763087118997783406992798734380035594179240518082650888922861750902199314970877216011268932094407376664840312865328963015860717628949231790098843006278690482432658823651324670659362217484839860736848326775827387833107598202433349158034793172712604771402487586828257152797885947942106464835479792595176665839784163904232868670629949235291796903136734543906⟩,
  ⟨312, 3, 1, 1,
    1303188515812848757523474075586453992953889460360155256852705291198476084174148965071412341944609101761815418350019806875028723339561380985711522650319626366236784743393029622870996084364302671676775004951358290526347658361585226549618387649314229564830126177697741282353070854005542733331118297246594402133073052531738684913633271991450710294413656995137501689112485926843355788565400709416040861580828145204095739488388448551216166597867815095757250440723144401487938,
    2527436776381503967566768144556152495495633805887592263476869377881623005934115364834222020432699794417067308922707192775590590481562289658984048065230001717053976267578677079671667043725674404373644441334092639826206077946637835291588226432808111286337485313366915263874303529295763841911403820200148109323802128038318905349173123315097763501394903293207848150589974031183509944277514016840466675058113455895856431223666706220408120496750216558507847113884362183017506⟩,
  ⟨313, 5, 1, 0,
    83525079723284801116356275751198826578228369656810900969092206777646969679915578615080538159839688040566437536828923904209695981373290598121762263356337896718741113141461974431462055506088716733806121008812456411140213854222980632371038783611874806351301958909811612487150097669097753816814987383367510366426141125059073725647182134504182058471938797818765347586662066331646099498659720945556839653352931423063032450482468967098139206846310195952530170442081652791313409,
    125269032267719829602559442846451491998094854477857253759441020868772340729821774031332140536554458612351155744369472578859164029394844462826696911856661559086483257570345391489709719213997297598682783131370430921429082916652239921509494367991607077614004047348185502291923896026482835686390190138202701700478954953372518260958773924273142689121887055613229697527933311526437857459683880360199632811193767069109761730885973448404169446357204192170264719987366868990069795⟩,
  ⟨314, 3, 1, 1,
    80877898509017402905332274013671420822818423253124923147728743982507337127552202954308087032415533727698040611702226253478657823904128294082857904060307139427150057059048612174090246610785711874235697291331958080072507745111876778868779879987095429324166209361424620438120249331252083842670724780107805253060062433981865644668245848391761671335317524580748512849109083779265793347283404448517920710606869415639626772692455524846652645270987343547693639899461616782084130,
    82140402119769106815429543622564131419533767749399181061071215090867223402041012803157108746747916396413027243392177944543474349699669932241759248954338641219334089337830653670098599433896870853104395772772981035747909206149892195818477242046814116481533541487771386995138133219406454392251649607730729493021313280741493875850531780961072251646096878142844219615344354002458712234278633585224544337177521713136515738275259387780751553416070226700261214539802174822549538⟩,
  ⟨315, 7, 1, 0,
    129406572845355141055646148572064463049779118261732009795172194438752161572133410190423369158808174019783429438117206619596578672100764383636171887816627144580202345546676611230111121833010993946453002149343497564404612113270991422704958740658907675240596569163829028317264206264479972449477287997854062228284803429503444187483111146579819200057580443007327408237315708358374459499768163422211219641661360369877955567701685439148650004197025097788274848698929250004863320196,
    169760122570272418634869495118280612083197714438816063195532521479369342292736307266396152899363440535610185035617069681038134031184587827270770834624760379402956668458095518450018084437063475100941461761533626386641127792097655637149514731100416123794546647830003124900295464514635242053166655480721047324864272904207843919524244723065145144693631097716943880635896476124886666999791970788511068354522730163086318327023672742567070798036019452563163093386251000317617538245⟩,
  ⟨316, 3, 1, 0,
    1410569945049803467358472245016615247128239650107696968469477881462810607401904768582981784820570529837722465229832112782241912921162564556672683951107568260021683629590427569247221535873000171480764263644740264253847917747708228718403575622550334512843495346403817142260565699406391264697918962100394581640196663846536869411577817426450715641728389637659456447475327177622715233624151008212466467960886643374524995409141209918494851703213881533732250018620939964610807660609,
    1409236784549110679432961561182984362693361402574705196952689672699826533157695055486037767527384542845575989024081411110228915993176264291357179468062692837170395083328806109258339378221260981005890736091491502591032680949798479400360641734488432778956545140246722743743205511445387997901956766339291948684020863457161379094058254326488979064884551261731859710830856891805727869338119215661440140933338234309655787952184702201225817655184263192926002196585668256639899173922⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch301_316_checked : radixbatch301_316.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch317_332 : List Certificate := [
  ⟨317, 5, 1, 0,
    86254806034774084414176082976986939814848484918994150975158169874003609482576217020973260804600999412609335854043705849951235751451906385858785108023533650229952835968733361935696289497454147202713232744766589979105933340748876666541801906882207590892850990619174204955982285076886672941717743073794688355806171818251992058732607868958649223665129266160200301139443090996165044495474450899999738741385064513157634507849159597160318618186451047485484152461121565321413302161472,
    132549820522437336544395405835560810684002049228994394266685363230348427756599976015552393415478263300548158357166996661438235483636627300150742537769205589247424267906849958651631119969715818568751682773234973938938404856735966808631899879362140541296685072187690479232545457621039895817428027111870478923205514999314158891187870677173904149111173620111379773462336559883572067597111033527491794608377478542465357559220978580373475877530961753264851294435711010067571776948354⟩,
  ⟨318, 3, 1, 1,
    2716506152276874859171225572166758229506784569655112337143963159821928046542419454256043104074118916026015694207983283319408985352764775709852889526332118079976690365545017729371871194405717521943514695154905003385155805764583019293078464865652214423999072034477482453380072446454996177451424081565143420577091205587231747462748383600735362635980363062389066479597974125714831088337722426990248822230007582823064048951066805405925886170833666331269742702980761325705239288938496,
    1441734636355079510387038197172804768896855160043266902874139313231180679888001819750358200505902617502852900301627314908789657674509982452213458920557034239117000856964005742161743218418087519319304255233273843501763595608120454754052220933453902194487338980046672795192848452168137958369573833617338139828189620430269081705995036786348814265025301322755971415143057785188957129322161827002206663658020191755576149595311014012891304362651013593839935690666368534700104196621345⟩,
  ⟨319, 5, 1, 0,
    130307489250897879838163991520434552612698442498566239583568377236468062355496833921237220127824087087426110618437487760513491986592000408086575236661731834676696178775504496921821414437176975129981150536659488669984480991918644094016441035859723168498129575536764176246880979181005796552107215472064482625376317132929979530290529094188470499147976767256413540392270980477708681123064113907926303566436106233877871216591692921644159350837865097145093621090645365502805311569888384,
    48851931614488874361454970574166225738170219289784355033152266836380517508573042148739694971957383989236089841486502537067956914927085606910005323073554871467653419781854583900532155434298050262793052630245858387619597073989386996337934916454716246819076266578791096240642325722915828549992359836720516045626923219513714837565325214746350574350284661647431406754832321898328461341778926462194455722237194172701029388865666281369569334093366996284629785785493842340101767280233540⟩,
  ⟨320, 3, 1, 0,
    2825122587111011738587714279768250339307614083802678974811006685392355700436573905285726492179757503822570647752970577609338533230559207314839055349789443813182077562167459007300074359705635162424064410272024421675743752909498622137314157059560653466132559735740912471323368013741646748143020761465394377201189232260923901678538079948366558004056147739166534891811210869017424374965074288150100957291258758047822606481680912963899036968818473912492980909611968623290264240963781664,
    1479091155940339060370533916877406735748084768422976403833496336617735095910290318600934854363621209721002748286597665246166383893630202514410353304179216006830865707597058205653455945929287683731178892434465971418415814490626224485239402388831980740357922764935744010520864184952513226343758233362628189568538250025593767714107208103435543353420182139669014036144841223771534038769408398626711135496064348951469886686318862770925300487475872680191237504137105633778900359866025025⟩,
  ⟨321, 3, 1, 0,
    2868455458872902258157351464071649076201390395893821537701135012357551646028230522229619832254063448249210437330760313591046470778337338895631433490771370616525031758390846886257957976724666408435289686103210983574984253368078962731319396776638409574334871925222900752867984928187814568686772787008048299185445194874659693372685957567612211350906437061918709917887347513777726719454550407453803869168009079842417863067886542442554085059431740372759583504795438368064366559618924577,
    1432955691534865368628550221052300888789308582307971706327672931153093544136251021645153668937229521146066463494785224372531497049665343245907788216811013063215754060956372901715559397434224380855266163961556171022241560190540943030751969195427739927555719523918638886490369249408275119261082400361242860083030514748439029957767768727361252818850567639704573059598555104065806242488770803971738346130596554814975637447454011192990587744479056405101642183925121887860458153473738817⟩,
  ⟨322, 3, 1, 0,
    1424275061454862334094296142890747096700751419149542280512092262111890596063089938069436302395521546269460287529011099042307915864229341730218214483109928790978448425078585673339153824817475343736501200334995200115827094177004758855273748209544413133463568813705480300041481741644473172069310771379261332582266924933879174379156033939259333535014476603344764198389704062490842596572155369059233362772692918878197368525953625656559514582121637479061827179561942493357394436820386743296,
    1422797413398717346263220121674273784467243991689208506372781828484105996740390386650230324424682566836575334054530493885706540347997318542794132334974370302829315311610114902247113664512445575133444186858590203127076723931691145774577553118657885327920569014510013211472598626517856245091440105156853236272499169686829727380451411835416357968694256426275524264035165305189112097520019664326330868555766617222688866853710788177455406065902707228983521477069958085841993069272479302721⟩,
  ⟨323, 3, 1, 0,
    45532382973055965294942600364318145641041474687838828063068154303858069012960668330263116283872597723734744298682823384593152718746317746574754858550009137902146594666699423082548195678161236607245479724563426297055704254778566224414962186206527807579169830114804515154109346654628945606901067755358508454954562029050427052731653551986514023200214207336015483717604930173967231784636358575484454428173649134960643550500011805381531811644833663016449021656142541112702522214893020514306,
    91150735435331300624127306406131633831925266905658217615242822762028525714487111402663153724573988007647175188589667799049411164160006099311677486014181863788127603321020357751150163519885884118532535691117685358961714166760599042601951246221550040198404499437107260681933174747670569836137942238188627995506200379977283633418902927139012874749051966268580924840004819134411632739009229138006759337252149515451909940081649877150388948097118162742649851234023973445255520080605011280961⟩,
  ⟨324, 3, 1, 0,
    1502521263691417046310719874151894412622139514052048551316528764911214769314136950876608944508262180204970702712847397457278359203903900722158589610875154774141022408027862929777552309626378814134525997220951494009259590116411874341500495376987420612430674977965628340697194177267506451345210874910225906010191797771992357016193764978831291287402251982224072830192368368050310803045648430563788082879010382277117748591833066452342316539198666884695315991548081498882018643636263990659073,
    1505365425558587770637471625146439922985886764140904404064420183052100837301504588959739248271290686683335676520329985773451823148819753348307764375302450619830001144913593826834892326173484107649960444180630361427420012034189372597356043901924214807257843968331086432319621454930208229441999819854490303640916243945818855938600356480492082940063528085727732370223226980369666401696223886774778817461449120482978186900463777302840411527607702802752457293844102902655269010904021272166401⟩,
  ⟨325, 3, 1, 0,
    48376501336502044123200792942552915139201257687904771671611266534726042416296054758704870193883771427382412609921001866501632560211540447661272350174940857771303994920022306917315344033571913126793535508409246925088067941211299199880120021104820957278158788934084392416474404545947208973265343138912748132316275876460564349360041386476988247293466474048983304335464830030804594498439290825697207502448989320495314132654155197787426026045355702016219881271111176347451501728528887514178,
    92572185333038570811076756197359570231447758410621656188417772909018868601725612319716881879740601291773399652214838915179552303494625991126041084518118961098656689186527888606196777118290036648317671906642191237542968044571101866708224540820201662580431438660106895338466992370106085454815464334933446286895201783119627675781071866941432894893478933863470354591726269507257787716325100409357626455547329269264083616957345729151878012655635716981061031358770900374747738957595058176033⟩,
  ⟨326, 5, 1, 0,
    5967695743170266819067348323674392785530196066795880447465494644463266314526715545912749852409000931330659442985372261165021003619661822685565762818865378060509448863535026641604721107628490599720641247588180776009038520421301434474578479444403626049858643256896056739526190871533586155295867155118735263149813685001397724711355638660375117338152056778131762984925478830986245744301347296973239716119765450373100256464686378763732283760709758374784949352229427683864552181255925324457218084,
    1497834237075760903014740870742587363874791589207772750307206861763125874710557548864111614287475463430443271188257336363629327029260563434335751178687230288613955236801093181445777575710995928354668973927014884804517178022093429030375837587324025719948488907872408460266261913053883640301861086008584553573278480394286428335222566957200679899182362587084348817178819591607694079704721210011366631590348196281018234285007221498370717057416774328256259418366115525104690581383645393491987521⟩,
  ⟨327, 3, 1, 0,
    98562341306705945994060237192847459798430887267122928738505608634378868972463277065195234832050756866598773989322926029070368312879957833436992808733048571536626456826775291712083136261740840612805854702534874847450971376821110834153840446080903493667984218387705266880797756767291489496628743664256135150944055999094782566311685931846576109803233843580418022703800958955646352071479622435670972055067822848029974845636778605399809612882150834559394011631406514147200805945266387370995942402,
    98469095481343128480756897002702024456616210440585976256804768903152711970071048434399693728343138689947717183626606942970719027633621515418862869471236369701314444793504396565318388138881340548426676379730190343827516977681326936745016190696372901869998646872932446210882153660727646140843010534112025753966634504943345443904026350898831565863865402065277141880520484356426895508925757936228492335902960444549970931695218070629641367522435173134782894034401229988864804521316665522463508513⟩,
  ⟨328, 5, 1, 1,
    3150920773353422440999990321030575933899621955453730865177149866618013489254541866447390966399659138288275866194065793945254678701277539638714857435160979498019748404001463821276048402148156390589057946185753209002304410254018398195423027133189223515664595343889248222828628617955535406202176128968706783116117662685102982734427157563709064029717613220949490776829936824379133718562855921498248489220811218383712494336950333032986834734856178888474599049024107510124878651173150540852016218178,
    4583155503869431581523634446209989643994031145692160466985268113036482251649153774811583050254418645121373132580332278570960109964381333833896759765097137599479024008748994272956025589452261579547296464020216752742590111116997489308436608757514617725451979641730794815685312214420476700539645093537384945357925663239553461021885707609275655926368226103239089886069474316208965348543457411981638080807044727710563906711877459149476929275684386188180420705863350017399039276128415163551496308770⟩,
  ⟨329, 3, 1, 0,
    51943872827855009229424813141158716100129048395683825679075049693625520880462287050394857436568463240766405752008283922756366856102197102476941894850171019898737050772760794634585233574692164775654341731227109790526900617348857054673777138975333334363283013243228789827454749374413535150623057667011687457825905974673784083248370125231197014493456427349672951161175922132935237567319508146637553022592997540934150494382875083498562829489926222605684151443046849942771909642423639813758563419169,
    52037863139468086860338851986831521906771648747356670773266916327711962256276822121549569687609161789664000492075034704816889364388236311999861976715860464617944913244252522749919599751989297071688893338952204307265275134577759402463078411821672933350801027284673115709374797893246552533485504604115587943080783898180435250034801267267821410679274344403469436272304137811836842700410853623612987098860584638670113266542125176625391987488251881916471056640223471296698796150813281887793059004417⟩,
  ⟨330, 5, 1, 1,
    6359887451143792336030690476781055044747953220553551277632699118732238235739324228471893778200698110150436441117070997758203355338464974040479274602109881785080359550681712703836791721113420941271387520035573196704919338858117396185541455429089229627675238269658727354903614963321767915354377697115371928424121017663255753919882065511986869229146546781241153598578447117030975746176501754376367230327079963799818456477804518114529737839243531223736410999070840547948341758240190407834402060112004,
    1662157678378055349304425759259700775349386644596338918633565670691344729505440732631128719915027092534549973452489390968865412313143779929738113181973563910940060197014522940631617654515784520423050658912794600059857557084377584935951663407627995264362865536290698486373374088632223997725004312462056138820462902583333184685213443914129996442386566622179944663742529872726705802371206748781211004811918898727255652163462603353430605557714665145810281743783813243608145334519638045838061227577442⟩,
  ⟨331, 7, 1, 0,
    53484083118878869182955518231079140604990751962858611095558667428528774283341690469019962593230663974071862374265759650452079243362282647923469420350694791706441212844564182132364232988538407948154831917622495063786708236668804526720585717006961990553990375392585370504863715596109495337769792220869700502300367388326597283628951166850100906226179648572854239340311804653941718266014014483179107330596224919388605030859203856020832898355375719012687094420127008872311408789513372445256546053523620,
    308288854902884477651664387721731087038403992873856635015037049747779395744963316532603702951668743761487656623352878679897662296458514248037354816743009132150893079047272868760915398606589176856806843211331854989258107448862215051216941458886897657441792081998306520973649241443939159554205235145310775351430856560767258871193348879785267436192530043935535836916708514907526183558127757753786671953343174626929909623827077245129929248015901930114980583312747738267126284901239665353437483782834338⟩,
  ⟨332, 5, 1, 0,
    103400568138547795826718364626707578438444258209464510718557797713693528870751485022518419508538357779655955402397159734406340251502530506796502827404772968797568635134644450403042199101897143340043659830126642891160547509887267421127573187121527463176627716023617482083604915324279155831498296634602236613291429306652938759718398028794316362591173703202876899309842241842093885276038369381155301608914660694929075187662802177710355098642220905765005019470279375830126457554225160395944340579451969,
    200441101043796471284497681650450871070037570650218558579754261892911825548753403711386500869896366636318156955058396127611697799564984023621074483598449932502607688935801226561331937434086380509245996044634466735843706344189145010237064856335505479570835049172832002311640917776864192267545169006483016001910186701306368993139619445971786366783551188653481368275579415420373391119765571599687436175868391622639397725969486798005740160080989804610418075837523777862795913866667736622111071400956033⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch317_332_checked : radixbatch317_332.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch333_348 : List Certificate := [
  ⟨333, 3, 1, 1,
    100169397365727748779812318374321695762720535655073947841141439168187534329867834154203869099604647837992552094613045962424744413034930984756266830046528360632667278517942349169351399971663303601054834337126425608287466616828997284514091525588615060726521797049537453472129054012342009060731499666709314970265142130471400854864445524326896944328026396569343757223587360840118617990601641209363624196945679132352617278978050000764774634858066170461828145790264746085715024865136557176501479256655906,
    53192101187298987378218779641669530560539392085378198411388483450107989190333662831013277252877452268710222339957193436655091612660615587587766474557983907115927150426669236890905948597224786541791157474006239694394736820664841029078056881016320744348425168404525505970163830190211374689772524213328710096920010783309593200443594227147304973836950719886725470617013171669786420101742965373729929290870228319861933843262942866936583364969385297920437563269574054741656130707357173855403490305704994⟩,
  ⟨334, 5, 1, 1,
    3490704624281282316420496206822541876917470161969682026313960451092622013502351064604930257689950635758175508023107732922604087103985445348547485941313614105072709268854888951565339226477928872716602135614568606495287971554721354328704538214584353891842948749878637577023359723289657978287925389539039867562236934813164228384146473810460706889492294053521472492275189797725449490631424609921495517735112385970131894325790317143162549696157333155250605002326345101181454375098384244458944340492871143553,
    5078264717862981654124452816710774183992070616298597628255380228847457243380073420180037653931847435487849620265470411271591336350108865341949484975903937329688687900775443702481159370043902389937985552358903440640448569496210152746966439862696058544239372394965075872489553075026707658993072993808539473770107007742621283840197737712657763139551846514319700280025963450086087001085147302043124335605544352428818307690116877344459263403120286111495723825305738543728087296161634633432729716813808568323⟩,
  ⟨335, 3, 1, 1,
    54183694891866258406858807068091762292919441198193662233655774439985352212171020844785796909903273270564158963704841734910027970924084674474339772709449940518170769119554877014119982844127260774558348981176600443617394218816372255870356868468575893931627877768721405607877090399610833092382153470830882001705263299463616695474002563228848641150742359863477819363613817135715913382280453190258054256941930544116757326061997076241601133437146881740528035551336779798625716616113972700437502862170453476353,
    52492008006263223939130867711923041162157010662794818036621933305436359643497997387728847987315850524303036025294378755413588068541607120314179532757673280744627095368745570396954687474317580263634725952933714207745842162719919384489281536674211836609448735537308551692295952580600933998114195461976226290342242236041276157903704064471287415264458614899523223770200994309092120699297787694388431717830992102726396757652332038318095644882346541102670900816780167311967955472792226842589391255234228027458⟩,
  ⟨336, 3, 1, 0,
    3359486910378603305068101988056877277700002948923551050620029280950150195718758166181029689600685109372319467260101199677362450293327599359872333818408220489839677529312979760762134448253829527467256452973560153576576699707885273005589864697013923181390475780359162267853244652882296914112679615438036969309880142988491825702852355461266487164836980616749199803101866049618713009451804496013407371341812460532485765018978805398450890750484138700768799091567137525605502941821447284958744913224267400740896,
    1681485551260503860827373210855933119542561093977969813140447417350259914633225082465828009710799670133758089661747638411563493688860627665996022093197111555171249081877327562821927753861252159345605408239010147491197189998730379573432053302025947071899323839418651612032021963026953933081588827378399026707692709239661383894147240673742401437774230129670529679433472899323609233256388178507714841447774825889324746541672770285874089467757402171769767090335542828162777341194458479377544272423668793999362⟩,
  ⟨337, 3, 1, 0,
    3359538070366757075920924564143223406626614352590332001845725366783434010651018190829913002405190269495529632057743195683876432992000302071899835845356175205040284236345152044455929544846618695562406818926614108393307705946797556719382602025698021515632034962194401638526891257551449894947024880734547624229950096888923799568275524402403743394462362892812594434185042314996688278505397357120131952766515708113148906808612213279662754555057122088438839090752879748634289311914322037597822253028696566827009,
    3361125581868339585392480948629743353503286741491762529364685951313201737797455111732769242466230777216376831379185113060582020261067861354396288152582929503531057063816209967124821453595890026473535096080632896372907898953387539488361181103863155257066088836081335058084382898234395644879605362098525175366270582499962674314363368233471266583011915879746311501299997841436819577037798681627921932452991933293916682198351837544621623888268966406635951675355456075504482084583415067038811095915591663355906⟩,
  ⟨338, 3, 1, 0,
    1721737862556742205698733037175877782606080052948925269574561076885550893810394392513332372111466040418698338025131306505772290419086984163391421027492588192871725242743090415785893689397992838547041022228296461336659413243279982772333135117886710678824233786049524623439867977996649563332615212537367651996903330810133405521492030482447321936675164065629234671300362009971832374287793297834236692286838888450964858590384946080794192578475995640032086285399767352932065898602641513860591981457858385488642082,
    3441845087789411714285002585185909430096998199044295219126497680733382391429201981226288131596395330779530199771778072118393698839147236515358273854144353311228703361971539924553264051780882952329187449697298379316238864989534047701145534831940915014235958644594492600206146423758916859449470656905966231211757000107869045854131825053701733699644231697130419835669244224596621422176988527017444937251941242699212144030112354297740514283041961589241028097107268539306246202526610021709806906530925339402601474⟩,
  ⟨339, 5, 1, 0,
    5269459271212611723900888273430963070764214842614571845115676838134274902376314862244353010585865645241330088970275560105911145325719795237917135335078038747568929687673969133393107232161887616070162789494987805472283158278173391568219194657813021985158716714427919346225155085007286793214181997420557379882375805735163710962437520263110354953733943698796044871889526727122460575465236838855469194077449072403081446706087933627367296308667963374289467710913629945212144426695376003236777212603722103959715876,
    3604785092721081285099352932230037081492722782139239854526851045553436930831530888675710916783726969335009417231416410291740225003725033542323447839689572073683487815682403139267934228176473975121211784466337637750880413126744687822819934242032116491937479656475955863740332706011743192240702432152465531683848777504073701375042108853145196085202064374495711232582376441926395202374574634294073346980886690768904826959329091298863851861767111697278623280329413377255420977245867474637752873300248197307861089⟩,
  ⟨340, 3, 1, 0,
    3522786477208633463266183508400493590497880843278101719716788872342951413058436079223925283982290213085252450147368268172188238267284967252483317818925269494732531165098020542048833670030822241178399351631639682353401483183934012406291281581637307221190348441803949943170693212676637529258750780141278713245181008509149507991289809923266967488485886020376842933976452137128789492294226037083432542535907781619196253293943642854568186824806384694462642220182160951221256682646339080695617856203854920890609338434,
    3524452778644131984823066991485326496026323823273543620158798524937675324499726107112786164133993005420384681186041293453886656341032902942102582679752797749347788926023866622803740936664482236719806635613570071819851749477766561625431935202476805838011550563363753206497681962499487591251045084074163720914679105503323282924357233117165378277551876196125859239382441940854384398712289466963030633337501737424249261895449795891478577048015784953135449529088279006223869166803186310037671456331135136052168164418⟩,
  ⟨341, 5, 1, 0,
    58125927349475769120190917822697979340453835406405293258507430740213591173687440529549523987917047166869149961319941968565015957199287061208164337104291568279780723370116629790566458780267372793180316440731093283687223648915979348108404711434806531648880056484251312658406870592017587923902428059975576897777952531304277444404569067995702862061873731659907959807425335932451821994454149157281318370753160302948505369470081093071181658940720954976615397681863057725798381204280536651132198867384655193624511876099,
    232606727636009060928905253016734507107759492636027521489469637145585900614538457544845872058880779677962979793568246550877030728744478946492595653242553988351186866456557919585445678759901969818741153750883535254697113655146392088625024851125394974506518801852230375397134791919175476066138275572213670287301131280689074843554884364198166085681601325723523154469780378240540602788995755542928854471805622078942517910377174244904374727176529604729076415793631693259840002450427749299328996189884147834368880116739⟩,
  ⟨342, 3, 1, 0,
    112839141595264369507100338345610367761029200107507780901715254036802774734312682203611479701177316137130183031056160319033439293328286664391717470023016521919737354683445014041136562694449649026270438999284268558272579028440528285583116178318936215992663795917696455833268293110119494116566296189914132998857801947826637856349861407939103791614421672490419373643224173133525848182525504758363361620784934740478007288174086488338523473863564340647909702009243093695136386303121866947150042905962273055303760151616,
    112727339710828919600792113446711567565435098926274179411598885339760319093995068971531778456262087577755923005511255249693311416944990830088954166007819965632431784704361684612329250678464300688133496203734360914420742815531610719858049011523726433769612890027455224622479628626959455865926273590174324132361106650142661249447883290011498647568334871198416363044805846453436441287399398580589479580756349103058295935054264627515011489394973083629364716626538914111376416481116282519303769539298192632998168363074⟩,
  ⟨343, 7, 1, 0,
    184260645479712755801175886801650718429726079122770662933004232895357655543740560682815832781053414834794443957345765809555503149162811125212544564594325430879277072617910242928504102301346405137027345891973579233633439157439831267083792386258309614066866725629859285112555791727010541640252270627798225862620145217697755018622415925329101754686663411023924473507979994347564118965765139719720061916203352568908884552392494283271808363620596210020983103683872832027471799400443350640543670346547370749927287714518148,
    232724026752496294100723898754835175086711307849424993561213578142790645434347116059169850298465661001072550833252156899064088383666511368291851503817307912354218661874121409620150161057003785740893778255901684537442688965275288754650425411406034592890209182058850347712602701278896202963202331843285464029733085564414367365220516525342285048891554325389006489320533863925853342435857644000141470926243164757767663523972687684623685135842675088875739041110933048697434697045552661738639674265775693015090208397492420⟩,
  ⟨344, 3, 1, 0,
    1847011066946429824067552667944260438624650888703385750301952437508492428073935658468292115244187424330622750128762884691680996397970548454727130958085990205694407277578102806863029737694827445618704010219175104538928271295687330911314373756810433967102686224730650415054713602318554170719734791833922205262745118669611946386665841517320921740028893212538416883466873376665576653109512729530625656675765937582588110568981648230407805688922526877390803013077203233354541383885069997991039382788072646211081449374812193,
    3695654838918474284873847688556695070347524686001593329711442361715159190979115266082286998129911294111863574531368808172918636840489078738187940602986380157913040229379255588890645580410870550348025656137113472408113820386292111544745927006425817613520467487115863541323490102373649668372631621647579970768364073196719752961244883928810002722042149268741000097099256270475249414013868112697043513288770406340833253312160533182752412125943203361764196267486335973159097096652770464814554528352216260152855824607250433⟩,
  ⟨345, 5, 1, 1,
    238430014241450326192710456868587141914836525071784828184103860090000919371063068977077169413580431571175333905481835454101005232267473373149484008091702180728127517487373478523132830713714184623238183405555357053601554405719827839725283117782325324573525289318035135831455635641894019197609098189983138166728130229805238235374898103097843162036296098687375864944127620126125200660693616926999365942461686423050560832771591768173877663752970560543703506402028084785456168222757334536484904656097766181581773884693251171,
    179383551915927279813829031134508464778060044178141183386166288280424820238633189910773106676713239078847682816640504455139784573627361790031234715467181608734205468529520738210687803179606125498776513226019904200462380311654297753957440083940831589371700440850260162800100439276671731142717303232378839998851568739755070260198716391352766693270232531097819426747877279258686190039421876465878477178505149655507462397490152083435345821015013464942997213239727041322946181704359759998161691055945362760291084851683069954⟩,
  ⟨346, 11, 1, 0,
    2306898270115055120047504155698359065985749687685487017303459537516104137293673611354990546152816617569819696892060654645644881988817865670477562974727420976841592233424069485151767132920552825024270501637421902319899241620649371432952466801469374905858096113112595781885066539775398124596603356440845919398486268416758745728434997856210527332584953808102611249673450974128020671360805412023359932091942276889523744928490187671195662052048053351125847618378550686295195553598248655099434593819869028363747819632296208644,
    19150538829388492888687010715637198767990651555789481493343877391236749882375293942816021974703060255448713744981723227897267684166118034967335237153324212709940161017395724377609739333819307910310053550098493007933026418632648722339505779082504209989140122067979022711479168268249189931539038247123457900847189097016199989177360481254611793023225385793325190963353216389470314634997738066912440649075289238159924627131578524567273150155656876989458756378147956306842400515221711623491650742853431460339536794774148288737⟩,
  ⟨347, 3, 1, 0,
    60581903416770973212236355491373846933726733385027223693049020231045163449957694576140745138211241107044771775728590606531117253271603803263504658945453475642301584471733477882828436293209263205038848830103814753578300200724231950701429958854085907454359874599621993378057661256329504733092572242613154573685591026168923210969158152088922350531531383866906311571759562865485017222084615099314123220940457807242644233404171134767955175288477225270919958274260262559100405500781289948058817322414921783613343317106349836289,
    121040057439435854472211299204016514687783582187949504788336359659582761418614587633171517654528534294846150354858629639245715080516686787941187821198086016033675127704591966801423241797828174305275562122680770677599961990896133330909323279936012171905194312922958596725827915557260116089036895820544359134688205349708642409837546511050959369938153322891534675149605213287064364608830061601643530155132006675192262168570402691199168367517545359095549343929611943350726899574021834512707764414988742197363091743603718915073⟩,
  ⟨348, 3, 1, 0,
    3996154134143209631631534354005444995369907235844978810173784053079916979545031763564601542122497407078337934493538128947039547581965194442979501508451464754760230882194158124206133602173068708491255802570621713933843658427229752002872587897234634682602611972030048078104120859675341709240907023042161855193138585333684221021389062643149241203722185120588839462489605559148569025031431121851059977342225985519787488531754333838504612703557652029496087573750088626292360985139198839337650445306965220642809959332436141738049,
    3998047201328749250539845236700690265255458735646124036524555888055502869512446179223161083228108702930187266058546765038098513673046699601398926079467205623951469938524332543224136277170839764657244264991156631390669756727122778140311239119294460329485090751310636078308884220821483761581028562973127204514479999391729633565575912501575356431645108431532679331849408588463621614464170395471692484161564852405788903663947704778921994850987846744586730661665738805059104652676651547827792083131045878127507435647649263386657⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch333_348_checked : radixbatch333_348.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch349_365 : List Certificate := [
  ⟨349, 3, 1, 0,
    3994262912045410932784110682555249381702009821373591349672215151942706810655169093424279605809301256773423279840163809401050731971685605377249496136485669412046343692275334269066603869765387256409165684584224925936434358606790367097417038679627949184233231665396653319308878398693749902400067326941569295303616975286962426039594911298702440318565265494070328904410889678565500890770054699052481098153297927197894944972936490861025829148371317296683538028871625305363565838791442616815736572138629475169232252882084871340066,
    1999025508941841493402505042215432369211890658947680632361845881539729210212471063998603599610140706799242873011583549243144318272575622097386825472085458469392614405520227394000836225941305683911734785666556329276936833284500404523068810385527859524260578771049774036946464707059412346796626651700685738303570467832507771421366193288324381834049229735247059732761445306264705924085465783113029271178429518730197190459067981625269648656419765402934043958251404725670589931393176566261198072024302434191687756399086097400833⟩,
  ⟨350, 3, 1, 0,
    2045182645392322896060199600725016918038782306336403651103721677476774787801330069053494799547635429614901437685430124018967969413339568287810686630342225415022146769549321021581141576393795969260015272389824524870872168252040868201772362313844770251096527518969233649977392907644007279177420420983410980036672018760428310812013683011866767317277926707956026986093306374844352627559755326537882014545765834028582584135866315289100216075724687664067598400379719327560431053103430014066715798589951866466582554332351828931414081,
    2049059709786286188839757663113066367035187369673598651804614575907456448781292400157095788038562738691709226179158555575248315871182084585679095387977157848666257759967198483602248094756991594357148767869681556871573271884978201105324636737915566881556254307821795832634852143232309855538548017159771540721222053516931776464409180116872430627055476706761313604924788487164392808521404143653836842529157405482320470531680137633912626229361434169790194319042833818818123096246251215815430994481428500661718112492057180461073473⟩,
  ⟨351, 3, 1, 0,
    63520977713518270035674327457244567007861317994315422949473702775157202736701220509439430944745511968101686261630772240989597702585534224797225370545317479896822056300990906616678554458343623427612394833279200094258156062924989150480262445542414552431589896153950250083191532020880936448013197366122459199048661521925470558462524814877145868578489604302947473672408608071186984055615307816693263972770215036462902627714867964149024825084633400132080469882775908548067351050085112270376699574281841383198742141803716378291603521,
    126981795657644787050630711787197727306180585220283625015181948023900028650695027313388717401747052566066157007530508124343430156836876974943663865031605430853415004041852049132200333741946759936429485975541304162195205197174545943014674730183610770750438558855640942373593493960219286373844310575536457992086299818367986480806716682067955107975583673040521783901585413302923415995336706430156880049080364822968702625125079950899668327510341602543896041125389434945198809670803834447935185569903771502285995001858979631078605889⟩,
  ⟨352, 7, 1, 0,
    325229070506617771289057354651025961798199986083762060654222712649546472298421447606219716909258402689438822372882343759468714781475771031800339858349515795093958840123853560661363103292028707687946782320222877572873860102280600306685752609037745948105488900653431079733720277242377542516419458374638989171000517977366093708808651269100365231611067226929587465465487154839760915610247777792116489846859621470227125758081949212747259901904161513732698122526797079127686206021539059256061363745273652995109497058011025920349012996,
    133180828482638889487736283437645552237200103565429269705268647713046020782480444052682870205997059723214955558296979484957157869201201638518742766764028707179191840705655136119901783643598527560156548027951411519083222867014654823068118692921694810769457525685020973881565968172353411929662248025792568435455306932219790832953541031469327320210417367494851462985656712065417958205790875358330639263052648017524996692075229437014093230238485335157869151988090040270651363556717882424970052479563582034240396284100957525848921221⟩,
  ⟨353, 3, 1, 1,
    4126810378384824263299994285821841077776305513388390992066321015607395705761527337336610373948868408793767398222896527134374789648621448405231987103402989494139165270370900192160448315800603622844213080121812991641117480231013611845392832335329720199414794160793074906465292382417507390609800532328672332099099459086780881711265195814116311599078901077304383595078235676780186726406610660084745214441456086493142409629859100189480448732673195882084819224419572891582288375716054959565409430143843492758956766132806789268369310721,
    4188348141293291215382933351555398929720680069610865640288338921089704289659728056895052802801582681815912229937594058617534474600275944302516909761758373094954163808698213686627434274359909616511108801487908650039635567574529438352931914953708297420111311577262013897960717544622558798476419912922571710119385924283271755288514093941275181804387806357975270371630008840604560810330870197201439657550280175320777387035814195941665745025978269454520451228060782504906199834719625446004997656024681754386307849052656060424072986689⟩,
  ⟨354, 5, 1, 1,
    8317265670156626763391773669855643378150999988367758826426723133919965234931076733566048576535780785126023505835662745156709017511882916987304770428458542120629563556452268213862352837785002216083141215690287436204555796208258116210650297628277860730174067920928632969305095171739211799355982987140531263252419887349778190363559766006403777680909580106804973978060412221949001144606300623392546057929365272174448129985998182659020016143900485976563148982309513803040854258564208904051896403724273614899816231937658184642869691394,
    2098113386985546881998707546238684911799191438279118756569570435767462582331679343386245243378673918018899040394299429434754390503306255852228779052290120820962473530658262196639975964910709378877927353428663093653067224885142829018024090229641957922924142113758411707936283924642771393805555796852827742463785176981889004693796287869932207323034982731755688017739476987980797780309596681250489663803696736499340335177979824126435851552480888534776026307337132831836154283907382668924915093020369877868541346219824594835478676513⟩,
  ⟨355, 3, 1, 0,
    133215045320023588401391146127859433265251525967608531007407269291218819874112038586185225187780817323482016091272004029607646546241380363736671765604799465792902937281714019317569409463627559604136226621543789734355646326632449665581202563167183553978083036928797732408417704661621362507474652523470647148186812468602136025397538939152203595401098813549761426067452959042030897154351831343704866459339926795252659318500115327263440742867778306784160209348850253116105558438634121365691648702550337962531731364370389657172315637549122,
    66545588745848077994686828080302032934560736167651891708519727565411628124045510355795764503672670377818842410434167949728853580088824058499931090524633618042443735467528238166950590495800350865993473287098220513577812212301747332770437721753301257023386883417548890464536511498129170804026834600246472428180032067121938866803514827968344628418934428038440288003618293016565139899958891449041754491310702843584024242440180778718727375986367280618089358208455485002395000130784133855634465521998755628465062799839343240266613142915138⟩,
  ⟨357, 3, 1, 0,
    72399189940850442954037958811495397159398990486461022304238790085423572316871145791940826463687409117979450295735836938412077479083631393702760770164222713372605637229747271532745264020076499791272587261527406565238177651061947368546006655801833646033219326644542963538365432565577271693019527612043231781372445803024904172769804784912467446975886182372267378888088815056536407631572523941352668230029512280503332536952206099581656467307971352357451058375329069187990494816521656278394067332861115997898526394081043087547410133492499522,
    138541468207558726641355945782702505150549719645443249913474322165355969946006812674450788565802334234048192555272479171133064004706449851442432396220278824130915101950087623793801222428195307295208671717916401290427342994973252287627869488116459146976863547385604514155746375015301946499135903189271476353739969624347326548587360584636483181285487417458567464412862804591475832829001980934422615296448831406642207074355343510342150760146080800757905669401750952203984196621821306681355300426476432772451625018387671481997970119526973506⟩,
  ⟨358, 5, 1, 0,
    4361064910787015984771734544166259580712106467312588491657732798698980055085304826845578421168524373175068175993542866147070982286235422227025427572027273950123740427355656048311872095499528120515721608208494442161099878354268625757330306626328650509922268166734332225584381407911123037920579269469227212525942868893846385857295151382788480319530277561194116707645201847907845047670984195028723120136468146485466107758164629485187736412789253889791728765231305361570566140470900781673869305609900378028874241345574920157868718077590409252,
    8794260818476770698747076543272547238704368711728742362874599777150525300659155046540088572690284667408421579882215870106469819180363145979052791432341380458067366536074180571831882485339556349165573434274447762046261830581774764174144477541067582192505503785566356176795640076394884495740173409389556616124728707613181242910637795960735817832825744623052512398776563833838328035585464386090714829823342744552939298994998925186556428770599405178467320612498429883343083489419076834338305835569531678696794254567006274475183573920278186082⟩,
  ⟨359, 3, 1, 0,
    143980816255112145102627182994862420709230442268202457594485479076867384136808846651318363914498650459383646460843207249413157588483990249104746643826567387004063179805564563535628232649284279782739025833515667916087251288965065725531629696037449688635337694166629709030340044674693320007147841888513596700588708083354347698780801209210904549553478851752236381191215004323739868864352368927845906283556856694250021300205357385767529117343611606166143972251670608509444370864173699396894200166307573449084081310832162699287791853377634207809,
    71956475169123928858459767976211862987967106207841915082570724710865251164279786101145997412407640938652328293761663535766086416019344611774191839376142046747548143241765299017282350145606998396233218931996715571055083398122927460320356319805946812428948503517773014996212029505422697215427383394753427695055441530628029560221057450363832713404088889218090580022405422754047275020375715470447274273462993461108042732783241042233334947793664150931023389125336896000773041554966680156454759579477299115255992402701192563027803539436549998626⟩,
  ⟨360, 3, 1, 0,
    139547688961891504541162975772080381780229657329357416639380256545813090757497324853179743622074860356325074268176511006024448806653622412766959762901641397199945752350105401651979894011720713389667630714932727841788838812406228328642916136287481992884477762740135593879110585084855226723984558266570009096635714137333024453230241152778968588909819651504093598269162992465201276864210848818090374751830026253811233718750434456648963276440297348132536617083030382710782468404595809405757749854420378522080322771793537129977223218989995394113,
    69910188029886821430214604456093945346142478594873268577782727352013717312335237849755465039905278774214115938218889577900779630871638116961554197042012943539799606930791001515320028226608417500135412325596532166954923591199281616562667929920623887481697645808867900580806555043328908572037907127890952206715683174411488410620937975425894025677834610666810335839538462418056852541376151433890936132169813948920763281787388581200404141202037419501267215700527178612306304414219573569650518750480817363797176275421122452991092596449560560642⟩,
  ⟨361, 3, 1, 0,
    73681179872699108165297080460511083461315761927603191142582050067924589190452730776743707860502442235719141541875442695562697931377652080844235464499402951866373023470058221304755867542593935776900733665970694751280621325012272198653334843824404729449617991867087576062837370316589470671650905869920333677280728759099545863184543076302840211048925681107968998310743266604335092247875023120731899027983364462709378352268942663354949971938253819035045243081219086100578092222153831313058075704780121852602307175753633700683605247004337217013824,
    73820797627736872086413330662034188222780646567524215077947930847270320226807333270448900241998160833963738227549755543115022296117745413902071854158424198593950536855046646393497038196812275339500841194195574144378949850143943454086093746215878332845561862986753131276428365167822700241938209197433434538459592085708820170574838977171890999985860865069727345192408456861297344418016511782287689430286646550712189811561715008360930643793053269715088032611829479321274660410020784971970189940257835696109163248950283146398951795676439438721026⟩,
  ⟨362, 3, 1, 0,
    4715593259027028237796008047440927820513606673204704281235503724157963945099301868190258445337242666306077516565897260529933739414620663009738723219033890968432648523887810338889465805396892788289749589911331319256731192871123683397686058810865094251661968865345805469603392840297821457410708086989109785075192805519747326779588925680360509962454412686681532634422994525150839265290951487018352133432152307790205974494855722890806627615830093268627692858264688473456063015627557263466728576122218539523524157843539802034143848877896390736379937,
    2360032626986269962998796734453121206221244458191901503708499826422084881958988251267558644599882101301964791277153433074125457161500973392999603864070831390397868661369802628306866870109195815666507103633364990746238118811593382915122158082439971207733290708169814104299800846052141538795560719159410720383811465451872374235413014778872175636102337945825068126897147407836593738500197595117741129544767241720266042117984444783826851772114877379590193743222441708891377569290274465736430538107660787086093358568863412776286480539411663386838050⟩,
  ⟨363, 3, 1, 0,
    146326287731387235051769572946412570043097788381269061112198512077742709806323124876543898383738566919730324147982023555229434974637879927580041392174648399168878807852966895756174396393796290415315973113510391298707520100942660555051658889972377036348745704039667308205687316608582912102479631521144564406338009376123951959371628434753278510025237924973031531147642383718705762110965932367564477190811187759404827394318285794896403350882785878598476136805052264922005266780066829189014172948368761620534424167031279741403766885399507053743996992,
    146402134008402596576424439635995913943094908315475004487066675085958739602863463913024259151457458976157383515243488445226225033749613865183601503734465035048460971537487465102475976692671921832458601740123144118587743311106754915558397313206015124503315511987696786460780832220357442468875668007431227146070973934225229166947285701710456067160316899740765175748873026080279673883673414082640923586907036077194615134278846473216492728664281263574341458061246267398199843462537712710512427654810061886573327845275684960883993560953491623779565570⟩,
  ⟨364, 3, 1, 0,
    77735877458522829154875209806369031298427963266777160916888355594896045329270860804275156234177591153773964141805533074213835576963465931776474068031567514534641123023705383512992152738382442339898774988552908300099296488956340711861628746263600017311245955036888867893396024941746524335395105716034996356580405860723673004888871436685394724323826063453564637656809841661770527332740351624103923732116200638401135043234055189572536238274588938048116248792543740430801132117658948187892039523010720444334828462378945484296848524493896881899898914,
    148759931691863112638388703872146315249039214089403367412665718989299146645957431211881099550048722817400043361998563219779933300173273754246723308217454025130448209170599178921541408308787830235565490054927314226009585259674841465132054752756480225439997123717742592960944778439599403759505206172290689209444486652870876850777154481304207558134559647048054792135275616022482170795343876135843065185431945820094847247202245484696842393967035761992417342820044561205467583617029359490430039480405447356642924989372287464354307155766258435776053250⟩,
  ⟨365, 5, 1, 0,
    84512614647379729580729450271837699256058662393350626661435585704516769065466267413137923751089674884634338511739536472709626442298540233083744774503386589752830953008600048135457289649483941497965933180286964522806798810213488437595572283796576194176691575786156024501118987187488157954140802420114334381848038586810360709209990763510191706567496896892556321728918662915039263954931497992234759428467631702669562379448689462442447109466080912311531381797470242038121150347297339690225106755055665303859077141988601703824707665038272952731754957858,
    302241590227279982471587366975801011064973528421445695835880001105157952279061359055761521643723582871627681561247446968963914702748484476935055831424159821267520015004123967359471089221074742146505224831501772400399607656405071865562647446543806911969622194344839071095500209232118619759191418022129099779551087799317333685332965668009213802031154911030737000788210323378214641532111896626606923968010898245647492920508406307380256211170701722805945656751308661120012143540720214350584562957232459096734239654733052274464828356157116572695826304033⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch349_365_checked : radixbatch349_365.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch366_381 : List Certificate := [
  ⟨366, 3, 1, 0,
    4944728720256019185289352668083830799640131284354888421522391410610759536773314738396063922769352560167884558757882838014491702714338207585137570408852154002888296802387007101681210139299564907052321687249612602838082176671889934739535990665173006970698110348194565908159040787058415395508946150220563791048409504350659334581802841602645716528222552654737690992252841068240919026307788571049773826558000789156955689419570463279153483535089500058868626827150006863095384194222436265452524805918943955123745397868193952598202134086447269213236405239810,
    4947074585980304995983594581148337193215790727525224345839399379647641205523715464940142238634391146533140768486263140696863684215769451887076069392185357949076983621426435321875846846740849528541661888308552292669374231534886217503236821336301404308098220456210159732454527053228568619288773452671371291539335719401276367917946721975719049301326064707130425071499571734005940511163655037398605881244213563679034706034569679017880955861917583370619883255946263324789262142774862763187459364878277426855019815825919612896526139693819453594421993473090⟩,
  ⟨367, 5, 1, 0,
    2472478962311228363689703610089545419909810483463831051251107558450948114831660023168790244215304083768943587513034458471306934806447303554425425127752156234708291543789769441452369402888596775748663354992526961684326604817336627131970160001876191924155276341462881526373095441595921329665077451952702031924766079389296229687462940386725873872586636464542752507098478067543172247739439641280312908061012298140182936320496502228727391744907403455127451836822066485907675488607034703304547691397686375871440463773422130046278886810023045184704982646787,
    9894286495961236522401539499347693386480628224962495452634203174887212464043115234797937465707176302792730232534886250038485072164320983382997474366733023264998195281023041179825497542741747152006354401782169054674262340876213612318839728771880980092943976076384777880822362899621837293966336016464556477515802909394726853862577294127053278345993458358496071778136397798625208651850131355301851587718913554473174839700749994244174695735353931825663538478175326038823282217106587427390740173727706750106279362353489329157817136601847612103555688760353⟩,
  ⟨368, 3, 1, 1,
    81591645423441586666861108415947898259469331523945725376487581871589169167055123939162687594894838605570847088423518344530912001158813231403807971116382884497896449844211575561303151663523952774222443602177971907645151363344585998797761616719324306643139060539512046207601893918969075515320493311703087980117211647198168886577351218928211587714042989011356822854671037462255017568115784043643243347126269345884639827556648377464005590947948581015862859848216965576439536791378891224164216801454694055258215085646915739665643505887009721611531924308000,
    158378962197642975548037559090735878335792383337533961509636949625340893532964001216739347758396480240482727245838141890475850176080305200930416774733679061944645915122597683847887822776039357610684729824185440852179702787517827323297418584734846928490896230800563091981112282573078661846662626437983309465661312249991663255199494823275207780616552988811585899824449502185871929798547666207465728980625377330055520491880265101717699969119779862330228987105006162994983810953351219271510868535020198296096416640235124022260676733561067677252017847337985⟩,
  ⟨369, 5, 1, 0,
    83468265335597147641916129902184755012573095576354079859759595173262289149581496601269902792455063751416824753992119595191749503539438027605992491869735456120083218621118767618520743820826764779478109586361865051777237854661469660185810430141929066412825156355218208772185119699833634823568932056295099207111377727998827778091110814354890525977081338281626473533615937312410434626714813434874377712965655414841811238232390233976435789237657766892482681801519141830027098854353258835230014708005588436086432460126438390694354171274686163064583202455781506,
    162179907534797596684284366113058203147128055581713368143703441514632105122638591862982344630547095602061417167236735733916304765654689329669118462375635626592723715369448216767665514944025985939328908317203951449168583774276399843514124126229095033869747635651466384031211152664026440437930123586135322251003927685101573363487505300643426696909180218840016894318086265415107185314954161210034409851371454878086011626362713529238555676577635377518099131179331849783123622445536525383399940256277453946329337565365028773274478446550605280836065167040185443⟩,
  ⟨370, 3, 1, 0,
    158381303488507778784478624275886276088143240451326350491379427784762163124294362093972439573465487562768087759379882326743161274461596099479602278064837411072349113967141150942357347394192666900637940989430982966567542192607330927460146368302973374341603618152121204581711756985913891018616332737849792948791169701838694454123757465804469354101094935588836358789295200442465378410699748256839779016149645229722927277857880947295477927036262748700933175961932872125818129195750103350913757883114959892650490049049585789155469494391578324897304712120320,
    79269160406666518500334289685856689847190985037808717394166250900732158785104218455612896195021604961773717971819930259018631837169027988924507078275621431726938943382110594427533970597358074375683841355914256886006571469184199000816314321852995023311534766574742320547838913539415571437443356954949757360493835123967115306288813238125545447290361992460003463853848612815945251231988545368848981545230599792638190761911493110270857270617170740424586159266192614329340491090442330309904308499221194646787877288240972502995162294881750571276024592498689⟩,
  ⟨371, 7, 1, 0,
    246452238993553904244239409843249409170873710708343257182591407420069384373602591693087054250416478507421002557400644095489771496448345492263249060467976207719152171952226697760252620919510165616425339134514114528668443690867591030916283597210018166090526918876497364212885251307489800419233079061055923089910735901968768955380320660797752410891985864235674749304264824712121299778139937874161051296066849040564956369605891744329974665057610591732620796841492590915847665638110446327774003594029542185757011156753475025951160139610036264722126433360313191488,
    166087108572059279248603328489580272891285993312071669812422449163947931086689644015465055010538700247419557411340717225382416734286092466451087634356413623519904937922245800514926923991733191120445518316298031532719802708068841888439465286900275077344471480122085417294958671826163243157383987207402134952807910184083987031251061302953247885720606713017857704009836533232501971124536335488670256338258340786906948589476816604563482961411775260793965465531376115701939456442508082780294920397884611306079315636443859829328909319280093891887738214929534092293⟩,
  ⟨372, 3, 1, 0,
    166077211920934055214868376570243514421696685049153428889564691321363365982667630521324543429670802242127072418113517097834177449063657109111531897713418715988512275357106943311938934522908559591289796427490239018252587443198786327310482409128723914337884790181375618724206819024498675603674462667611055897015851821938697446672737146420945329482785475772541853915886060670704970139137730136646398233972121171409409757706093673086804476717708814913540906989003475793070372865255735843734339135132207895363573276808280590742338475597982021949667704859097366592,
    83117128214536622237168066920097467025480319178405545853937440672835522362671237276394154370444206584764598432492231372030810046516379462742907145444149237804765034174024184506312081082154351021938469146506424326721194605468749470419315005359483037871046488072554602925950147140285915066995947521730868021343982962918237898020412270580638035114823388554812141040924708808590732554010116764449803170002338656900187808976337933857935984711235706849883134622674408466461723553744923303923179240085014694663422892785395310672823239535384437347806731665756129313⟩,
  ⟨373, 3, 1, 0,
    169902098912656506542420964483675111123855093387792864494484869395636760260282251420498970138973166162985203071862497297080977222103747851451870916495521534997081683569341188565380966203183383527583616330400474378041497218665080029253104856410711015187862498253061505937401694555394747838118822288117914931202493583753471956652895407108169830207932122704219235756692848979656538416368675068211216305723465307675216197654295601957117437607660394077294066372656373194316774348065990802465611993798226636226042838927104332019686340999864571202105182257117977968672,
    85109501608859669596844917183243471822019175045911449727793187407563647182823343883029363871141307558645358536459737955697872226308874414772879953672170021691333953441419460427530011948983327283229203375077502980438350844446400243018943886451500373523346661365212225618101927506633390167016300409731013366723108239091457520524357598516784778788318791817048164819940631397190406692300361362430412568154969706604555798010491448252308174012554094841724518442164883166741640753856633955643297867420913302545040915410112780332663969567333788051350744998477060704321⟩,
  ⟨374, 7, 1, 0,
    2890914907377701292857237405614999657409531748158385673141494311847028492196104686597555886535641134667298137230112979637720215504911815647440063084507632277610361802668779476350264467962735845908395702099981412952659370583966817768025388617341640891053672930798267725671509441190180904822964496329366592059653463159286371063639603711934384706532088828906614229855220841783061731572168310763898665893912506491661098510997392895912353634001052558636408244290269313577463243182727467496422502159006115632964696347841621516364549614095717496533130562325042225615045,
    8165693155563447551800041762445192379757809007894266207176869802498587853660988531244641630913499183770966877264639262662822171484666439218190017231750353722037204693907306432943828284741908408638924722384438824401683523815549614910396432493964942906180332224318066778646482964467781461478494182438096437586380197449896676145902287594769136149460768803287841127804205809079914387408034242252574372780969494687372001777470918101575003766615446666379549002762728700131354372517903600021033405833642512599085935072229558327727934135528511111666443532168658506876966⟩,
  ⟨375, 3, 1, 0,
    84433856873770960106388248444176212846854766168968422620593649904671116627169992140588937504806714527407913187389708341723047009203795184624021774848684932368286674162544251143286197146567587701875203621896709604928386874595204596423555038777504753042537264614973305076630871885548941143039139506453861939342487596003187993998361978733520506106593707663511604377541137451084882574225513092527871247395402519075592226825210744353378795380067289108021057464350452145892536334610454990822072403557435054863643564947969409596013971240611087162360003676672418547533826,
    168787755384051585505831513306315764574451050680734479446996081137087470516101003837619981166670605034135515138347896615827173919737885454540294765229126105546039394118778833440277253716679402197044721951221634176454114671765720127810017237666572355739492806326445956954520167877473778361001534865136023947016533032494437947711321728555914221162462147785179925308130617376726382037619112415994303094258471416844960822824987336535368155864430466681521739752225785986895490225383502641511063394905071743884988950945931291669291574943001447093849335246691807459803169⟩,
  ⟨376, 5, 1, 0,
    10799775295390293267842974784806786163748752290334707986992856318072502549308922707178934331433189638722386932013227025882383803296379430946335287183577358689340532318044990173300194958602953303908921948547665501235913783337896642025247349097809666836004813589139753202227870803652609504785009231342706888133043015730603632802389652733036626471130312657959565402836709054776632586526829037709231430660479872864974741645676367356869050451023330040116210540262450698542572621447633314950138122679312752689394292490776655987193354825339027520428455521210746927436663872,
    8269402810421795279278442920472008356498738823373099356842852230178003386622401270529744501429597426962072831981740853446883329443390453125084139170409730186584625466296829022688142429023803419352718175974035812168414269940811398545070142487971050658598128900757294106771177916937272965589775985382759061387669953205471099134330065421374703046287680861743127378460141819653046461813274038634134111966021707714461587936049028124808620781698232079557609420431156282304636619774142976995077651515151812824881319720753395758302965280172826281922506615451267179495949348⟩,
  ⟨377, 3, 1, 0,
    89246504338400213692557925257909120299960355039609150362916109218299918185829718069886351716429976428414445215004312581633900365104015612537471406876139468197309956611256052529372695894235480969239034281407182588047501961887138952995692690058309429358601359404731637463832712439719332859852002341968449719124593064692863605769911195025751002109253966515774171655059983870686163489705275861426007222959721111103968067497673612782307718832979993452967227636529307009997174619586164775450764764722738570423437723138243993492315854797297867439724697883692229864232879168,
    178155430672594955419347739569904817430601153388974126100267759240478623837261061431750557982039271905924401943414107870241439740171110270830347589838194153223863731725678133355064590176176366256268675167593959844695521062771207552465668307839897328332418374081960460869649211711447551263218971454589132268103512491406608434388985345512321790525557986296920423804787910507711988716233934493363926358862052404022152938242631240336110185131387008100342118016756584300705116439355730165868078105762965829714384562672982890453969249408202200648818120026946695641046220865⟩,
  ⟨378, 5, 1, 0,
    8637659852393850655485248264180505236989320582413618992178225680488367770798461041087183041036948362128508962272747059271539748389950345866097627683239813466544824803003498389391337332436443595292514600442858578455551371451622061010583843795182674030666421635948143178444262441985068680649814837789215619173721174938598111217441252332781519590543903308003650035280107583029558738876034045978331911690440977822113121536091970786953041797389165944090151390738913614970679487823923216316776478296662162673872688112578781384508287178387435741590272439259508647148219532288,
    5622864710203613316572961149097942507267469457323827069136762517330340262107081221324797334074887541187586972600783836607475711657834733238012597142509357291483487998313432767338851897882165442434439500619843576374399071250150803472696603040037111259294016319751805965833111332757085869075249833129868259111160665504286855319222639877749420703736726407750281294252801273754933179268348598524728609146600005415910214035367209076287347752246988318509149122318493848206953671504884921170794413124555585713597691063287953713431630383107061761066147620281549670763247767556⟩,
  ⟨379, 3, 1, 0,
    182603915156673707818023078471027395915069632050248302946777173125146572758553469391664493922759893477591196628360672175581206278737531481162299917608768272514135910764053996882149929944373959525413738532551650045253950604896362938521013759921596817567941514078500412625117369131605005968166151940465495910342927154066738369441109518708691395673699439657498686487798761660431307428136171752782903063003758733634226616357820198913633656504915614890335579152228907652154747467275395533157119213554916068706135863687026644957623980312681047091060910094852712373395705038880,
    182431161013885632972853212374242605731360564203270245493393204568919311962832927213202848570628024583507499911869289379154708641975047848595680875238856589570915063501863943834322346479093298382848196135077113405365350508909753793727573136394824146774563419567496134902370368729884358235681337551328808695197074832617181241826829078942313636409547900602499760626644605831314245615951158307016485879899359126319168897142587095384913734950157558147436249139165383641692180546655524318330520205554814147829670843864282865444472482837961100391631761461934344340097142423585⟩,
  ⟨380, 7, 1, 1,
    11413090545510565875008802784868018703061069539653530736635617060804370034543380302886838072618630482108212232176244834325831453698174116923007129659181931134092509756710572935231563896524791335012889529224450284806756684560218972466773681223941352692010014357070926131407085488691094709938084838926368227027419592112719544405264322931051044360972354488744546781958179371801456674776609831486252548472249901607801278023352151417175694402307955943160782591289892981184179888363403793197325977734291606197843838104455431356666404859375856145370440969441353328123108569220129,
    8764736646260170369495605725485129580429237198731517658707563875257180527255906278757829537927988042333982824220895577862430478744192332376092883096157965271789853671341211129107572300623472977356482503932167433102709459655110930055255148196171356988362031274836571812429266952602044815682023982543779666451468126740863621368838358600807070481964495086672977288931017219166340824176889414667590404918778626922992385672280648966568792717396594394311499403463049279753276803370312095023342688504687412067384822880115329311101692437321432684997556308066440193404733449438371⟩,
  ⟨381, 3, 1, 1,
    181231535388066691817010590532905991320874198332574117662454560229201023152820910475157769831105182767526918629909793382366037924915888862202957754617411808168110463201542047444886843454524431370713223904085202685183883808818010859364807803411127819882918715346185188645493682537210111378927151030644822327375537926178178649146535389686734260858900875497796361749880390445763595224266842577332231832978718983460719876912235521524031727064625146948224784233142894117391233546774539346523263089430375418898170439074994487588987474000389146323645512251450700848888686898610177,
    96326329231030150224324867656075372991206505101546188979620013336629959370873061549471225478539696789935801285690714322871661208427379208877745843141755198255609816286584189233559563158182092712917885377043066357194164906005203530672673888217393417883781181417434660451340877083147071245443354795388536449105411071151560218637565318769183942150371945208281161466897075367436492222048014428391359959328416967504143515868661517128645194589242082628693860792214752990207250227490203334050819897808739452419176506379509847520894374983932190992736139939814819819564242476008450⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch366_381_checked : radixbatch366_381.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch382_397 : List Certificate := [
  ⟨382, 5, 1, 0,
    3269163344380657827357106264732879739349609100221687966791101849219759885759549330732706290442838070097888373360831700385875288114550302461755963103335302802590530215356364099008753674073210610441610153919082516970622316926222412049439794021487147086060712986827030204938364911474774366650759510591989852722831005676383727477494830676589602350055679171495803027989698137054983836424567280036939120274821087002973654520122505698827024397713255241576188247747619852966216263849975076651200481030149335018387808572188148756675222041932771001572082262608160936033532826310773763,
    5898740125988218434483769551810850526737469499899290883258525275921208841807034908540127375987334597267003332261351019202248716699823839103610368318422561040500633955913063380020350195192799169950308661470090012733555917066662804575714457494192479000784581842848162973931779678999010439860987782564865629049170706601568994856743167634972881993278358354674042145436340899543653530763679334725253535296436969106498085769230497621497013187398160822449751783869673795573001474829537099055809460729991943041742960183314698099498755185812385394022858800292368962505666558702980129⟩,
  ⟨383, 3, 1, 0,
    95739871789817621170150270474446070317609373923750202359046074259629492033880874276670974944839762985932561531649047075266479317359120570044270508974747622143035380882130786712207556716841427675021372714909362986232851675438413193020513908703797823986812912408553532997967723326327085285547462978954206191112284091673377561219101791341092961278769545320851444633362686351462872990035642010295243900246880753286733505157802848912893241330619767892598645677821749298593202686749153029122213933350120828441354509741603131912968034537659056876107170958635230458451804727399221249,
    191380587146146105869859731150495732927411460357291963841320857439833255981566024457924046983577142140950930468367138663359915897344521513757443935161033708357946639429938226528311992458019447391466720054394384926943122442665023985614203746604487330445245212946464504018854264001415409258507602471500309741002337508704908492144036636581403573347723215325664745412364486302455781091189252140381569522434175572874140317072227332266137474465062667989338133862454583514454401944430832530773446862601941897324995577521425078210034324672667618004909876592258152094721190441152218146⟩,
  ⟨384, 5, 1, 0,
    9280416057162157104560141921807276820664161359238299679539168158457399136760902772800124173440498941658817231344119649139923350864454795180941606607219959784507247281186404489720205128387555834621866277035563408057476949591239605915429024471168109154937891838491426788362964407117470551597087559334306242058042196332749547476228206965730754409953536453646394267769464776592695502847801776042883321792765301659097575962223599572354018763411073698260923255124045799005852671881818150860718520220965228132253157849398013780663480714577982524701041224251024512603099349359869952001,
    3165031387263670722863696561431104707263567550955820941176346446774770996919895297120453272592829449425954839942595617301881277330600457825012307564370062288857531201344658285688861691903546952332969775311748213842293820636541483727384390562979630319961839339256425532884520286642256661998260401116036533497169739569434522128666895854296954791859369370421468835889550237398165141378149899777547875856940004607606354657860164526636621316560478329272936525948685644756287967356714602544285066931514563481203033481593705758234582431698833675204849454058622193925610288080606987298⟩,
  ⟨385, 3, 1, 0,
    195883877092863142755962811313937685167342418617093664153716535246918559293651761574547859311393289873781773452692320147982224969689585075594657726481657586995879103262894612104276970090181324975121102866767690710333562411014422762402741605679418394196657043394844066300397904359156388951951181744868494710314223468054424784653402616860380088595533997055700118148015668701487468998949552805843258723143885923696397883471376316035210663852505967954237327848402628926853353407608019419593125764469628502453194010555638905540882772417686728001167618708307747151527735431547642250306,
    98034821172045523424042641994971272398858287809672047571523711727961687296512860246913901663694748696492862687069760434067570067969615828353727335405621030906125341553136590407365861014231840344581350645524678078621487174937944678367451978430968166292619054921788833502161128737225350959348189017547289756282442367027676430171601656606006203931099931055347991876832421581367501618585424586061248667530605713043006127470195778038015251287022746360486968357036674557862908338993291569893742819337839291142728013188162567715986431332968490258150991396239943674939661685563880177666⟩,
  ⟨386, 3, 1, 0,
    101095326976554077974673484681404593435507917245721119171742884341756958063612966979159076946834127664132618772540955051924880278856660626001439481325989833624257739536734859105346085806219054233149745701974693581268111680786895324702137262171617946189391118688228729260501945253339671280626175712192298077517365952774272052548256970662247924784509112857394309538075834570152407160753831617458274368620701777025929450556283863209598749689115089047821109218824321075622813791429656996195292605798524903505735090379764792090157834715188607966911413150274367658135892632464039872544,
    193098527632822313622198048000830581137684198686918228424860429314243436278861836451060761011644385672247804500838062823931669639081177406226791311678129477731944844377077443431739869948744841032846739021258929875157077950530075789645939637884603264917719857344948967705189325639013445871232715936549993170901020313395811498982838885207704328426014777193559229778119667440367119636916765014757203956138025191225626977016768302013206206170118419784298391030294651814866531542134079634179304517345598504741280262856334026849906389402937116929864129192609994019008963707556642948130⟩,
  ⟨387, 3, 1, 0,
    185671843619061246472600651158192258063894992589869587507282726201981527535266765960937973713366946001825053806053800704665808666598442415604765365023408688727622818078475771477448015167724029520660224447981925919996933524621087870322999480233389976599294085644968699836019989825896985079616171743680573502004052466882837886466583708943247076208426780382377938636421137413334554248896311941081011068817085173321404725076580323957461453239768015540564716055311738621840409616744082150519176647539364954457949864304431477670971040785399171960168141786677811300701383068357787649,
    185496178741760636885166152949707843657293554521832599144701682303763482137587447507249765994198109832796058424422511986323690720125691374464761635072892852500114424129843021844780314627857973756831593985928378639080928408273691707505395816413909718961434497606260085316774320272448673656338678277641536084769884335693875227070186306556870502694171822154835610634917203787613748967130395537402400665646281246054118012626292645443961703692497096250294872630834281458022944453247144460896736720311464922843873877840429326116182648767494075216083903392595271719696863737352880130⟩,
  ⟨388, 3, 1, 0,
    6230303193317955540751248290514269665708505901915409208525088054469935302126257797575860324096498522077955746964315073268885246510873425639959570186181049357784241031729587048639439887860783355935414648057237948915562721802666552899380611250993376656011810047164328969989242919010482803978023304273155310060842770883750201987810206202991166390899904678257718103652930557279733435509424421851310176055718576007955212299692104591311394832105617177639741832341159970268434949450804649895603948972702674210380360345137847914079271279873410828357876939361299657191453237934630574853490722,
    3118092731414335573478904003543322684157741881281190721568136817877280369624172171381928820334360969885698666482737605592921637894677073633819907971412745259594137907972686975754390776420918384618898869985423293617631966582455234245770431376346270307327723149065341284067471947936615668921903818872357223174974889801457353648566102347712704913275190393488089844124298807923557838155301786062241319176049432331272870493677870872336212330826220151448563769885713303275729574290714001169758840799766405984407067117030050849696673049490444492592201140060618460947018893457048143825732674⟩,
  ⟨389, 11, 1, 0,
    122265666091128238319967238876737114493495915166737589207014667396954771196056832305695056121522754775490339505939210567598241625393082702802390924942502029651812594963136972863722315924667978403079717045155734171500604163427501074703553820954080230384641226938877403550814695975392911301920505430586495464264359722525937235369488079939912832334053581854971599140346663264780331627958332886973254842163680428873522729999067106925327365077518997836917745242788837334328633826718005828271793289218626374070273814273187256590323050205614383603371875463077666879321710788109651608639636521,
    1008608852452973220309206403994721838230278422295048550402408315440441804218519116863409170049495766994599707866610323798640314310987542140058835743229787325034499896936787405585968269203390425449915829648489584321552992559690227387593371906686798790235841832289196755233849617165727849028451393621070022355187001436982356503007034735119525942177521701611864447407284828091648014535596606099499094943388802142466727818392838163452221004990281605543809430530271704555187900781533123923064417874553249834165122715376788320471056975531456594563449078880656895687010526889431614738852320453⟩,
  ⟨390, 3, 1, 0,
    6373509000496416502120599481704723928238688374866558891835994489095876625021214230484159375970104369831296695536761598529953657904173243611102932588442756453312720248123128126399205382497189300753842417890776583562497681444100051538069772689724610976499121490522450301693174648567801786745490709343042292477236785304244975129780134829423613111339395493898606762464025463009172309166943380445908303661573635593493387527773661007359875154867323331191848423468887272919123007550862104780608402561001114447253292464677349982099377190167478534029375570396696193059434519235982210782122248256,
    6376523859407256993360575789769435880994686151866108289986903450287052421205839504245418856582937993101509011948871149530276570537844485417763198974339442863725525604555893447679255967622970096378039815407914840015822909939898283297249750436029308971451812877642822567989251776769581789360737517441373816896485011960879154136532077857105383624921254754849790493862981178334021762185929805483340831846064647631469270706905766997836687661788673593694884399749797577236724791952499210891959098795431803125431659467935502036815465080486969122268606980588656019410564403776243791563390453826⟩,
  ⟨391, 5, 1, 0,
    213720910697390215874377904911200389413350702948995354402798184310339825301738954374642470008523004683834224928505748573405867908222008557227650161916668543811616666972374572777782128887998970142398276153712565232688369058958812535889625607901964682483593609544668061443992696712380533974482914129533000327742400465150428434004156955396540726014952906716197092424538695776448182888715353403520177876446757878463841809629498342320987700000757117447898194277216227101482313568464051589301366821123733970312975565756152808790806557047177104996469123264848045676906197780502404785371113098273,
    312496059004785585597867605370790307640143756900610706769469612824583282521626262978455304983281236486455400042078950188894911670244186234510751929050022806464819717704204946479468238729805090202262041530364397823335377816514653633542678211700104695837091670446935253926644686602148913666327523664209439371224036419131855278374583316488210845701798582173166875221637666594994591737329748021375461219227116970479088025555764330109833041862617054717105509722242481030989676749708399863449541015511391325169163109106733292638291105538950036014334766749939379062909460206872442377487425506371⟩,
  ⟨392, 3, 1, 0,
    105167618192691344103496555852928997529721385372969606801150270138615759886000719816014476831927711831145703479250945870756692347568788828523849247845163503618490781224925563409378541731641686817106343459393582332308865967257759844623032722980717825685101426806643294131057598249014847494693544575422976382609859678704623896718428315600404900977817833480294767910915514680007788639762505012141887775082312579263424600696946505973231651047087695811681066058308858798960064459740963648118121592066201317757443969721441084501255737202314590740498845935791143246619632209445452919255778494496,
    105366683883329461581630602933089291494553221503801782965154219818145780832417043140317447175246347624501204146914231123226459824358641763969167492794406132326221752272220207001194280571047937704073688373103897776107177953147024047697010383433989324033687252561407730250169754573838298376455193892906295623071954637220738663909879701176792140916736975458924294893663696002883345125974420754080383738148685052942783397512694090073009602834698133625591641790795155812017426914465481397749706248783192280654456014333712158177678613584145541974010778575209128716226146866947041723285011169282⟩,
  ⟨393, 5, 1, 0,
    427885168474192565038702765224039085452188228724028899637531381502941294325481417516072632425308055107851864110799078826882075246405034610401207370868644885312539957397891047773028276248213273083270181148494572550680036675354195244815355560734930153197251708708692151408620440551142868476125194424621104974448383739850344712557606831645455395827003660003753402231697443264325757396433602348772295334922329213439838948632187416309812267989873856495524284415713178803731851941861746552912609589199516768934303613909329957887117868430596580661235101542151253971209849307593749350057758007823456,
    111362523520889278376377071702692137221109131808383168272982458188285272550724998828402083242023104490245503654372942968776983213701148995093312516013898233035062254655199629740827746328686139920207166231076600014226086973916753493757050067010525381455465260459533928834246389423625981521584026484024936607088608391709942070254627620642530117221212428230673914206948179482058762089677834333175837255256473251336800070121967765858680668502908179824314004874046498251878645274809780073097750235732126412591353820800269966474773253946543010910857849564099216581734995574315041260022353034808321⟩,
  ⟨394, 3, 1, 0,
    6895215607728083325153645548244280732142975635706978606772511819851624521252641409504587593554372793911539599464461826188329421235350808078106653258965886863592866230005481491204848603834878183904428072267645257204750932617266061623521923848554721189290560635986622700310372856726506606430799694035545587452075372647790387797198536229579783392388354917855438503609424594654475184040642705954809468294685062296133298844960657226351122452484955938026187001965960169627600015917763713634836386525685969729055953760782747346545449035907753317811033663232696823293852408586687277946660959058658368,
    3449287252370456995965114696908632765175901098008971548606141316871488485926619873852351053992158024862423005383022994254334509586555461690801759707250819995209642964340677011069002965380759807155025834329746567739181288088447039727564721975999028778875597724078794323089359231997456216676171917834050315414177806584985070977227404959911000074745997556248523802307419635533511086280567235930135374507645230021038636914691037128613338702075570600724983893532790640786100964914720985098693007219347831773558294017933015403681450506429727066201942187024534635304387063055634577390198334813144097⟩,
  ⟨395, 5, 1, 0,
    434812708359166983028460507643101011800986410091311505261585644470294729130992846510899361377336348059213919193788502748353802014930568818753970060583986992035878707335000346599465350493845643985604142934826008110879704711938078940747426215491156307810828037220956884624704218746201223545251576420510679944916784296590384598197473145887788021975310290247696359969915371670655124123732395370699954726941974705162714765044455302509075148778390786562649020207899619620513907017463979505487912112183504603524475155570059408533257234646621655412233068514089791075177983028075951091786388690461294593,
    324442354960130768296560397848207531746630414636855029559359135871953648025971744849420211243087365179656170434213222805373019000680764796350850780409236701220381614500974039181157080144336059351313517115017949991441739480950602582092097565152480849964677041953537999177351663583973979204590317153507991180122688033311291496123399637050724797602313504473346229275876567736502384958236634045554303157413547416745936703378012321986251436122682282743530566456078396888342725643392730299106577822587128508868837625828949239125054324528870027875441035050482294459810848061486211958125927935116313697⟩,
  ⟨396, 3, 1, 0,
    220542477568677534440200109295558107751197302237536853266136620496442619585088126002575947601237976455034494579138151759672533368690397709717822842310247496694606727285311642104818194735095427953663775123409875948436548187324009925265655664951593820833034100038244310258926476892496203144558129174203242769331341589202669821371009128012519662252549742292049041770394712535550300372914687550995003966800376221466048587943444207822177333377836519773428602969536606768449971534982721958173834022534253285729865762988843868724572412147433692995303185445854202309209050712679762868295078196875887616,
    110380560218471230290210325846438585658029674478274459424426899678808667359811363200766561156046570092595474521588716113442882434351772705036457667737162442041808301497782580951417934062717478905691892364409087498585179401844335551523334636311744752537496052337974054888029932005370517582507611807416149223894115770440288601091914508732539842076808474035640155554186573006580800627557897189367734328630355616530707942169241963126481398442362539477919721980411994866424291840007078035021432902174280944216439819830121826064236236639291940997651365497894332891497214115363375392528466915460382785⟩,
  ⟨397, 5, 1, 0,
    438191069754135067840926408247173792585775686982569667798264982500859803406340032575719859859036708815209117090560107491725077325902943290157684345928355627937515488360167326944731937909230390488268934989979761346480737662883469914261846258359579821632160098171936812983474943189229171550734610616222655075165657766250249378599970681748211839634369588022862156762622198332398895665935844460824362483571673701554454417409674162521143902560094879274389827575685874086492119445454579316591095155485759575108699837151442475183776756417301924102382386950053748818861304896268185906319303578392750754819,
    335657138889734254488449289152702566877817462452234329507889947662165218871285570417586016250784576774629472779748499118622685136635326762780368719123976718881990561530739000892806166700455156589005731726970896139478257148335272461917429667462825592351799136524004210893392155948388201916428931544439099746112744752853315348397686882609268686745263354555879372784525672168096692454797505479142708255346891261907175670241927226782799896980569536446538214149503596166106171067583326603777185756490044938975936041381727930442250760909290430717239378763946709788559462464048140612090887611411052137507⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch382_397_checked : radixbatch382_397.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly

namespace FibRadixBatches

def radixbatch398_400 : List Certificate := [
  ⟨398, 3, 1, 0,
    116451383246537736350537807464680765713202974583771424912539611154653818554098016021579599485962612828788232922391626002514548463533818255373909128567813600223735655183067088688670445882308907976142624623256419336802863353687666407484173864544843010851856017319058305515411241003717024090276008400303021923569872581350138798663968956369710056764153797271883112687353548202964238903545524190058402452025479460643078191360022284124981704885983444347881200347493600760766142107702774327693352245998885290141943332987714705213820093303242049010093761649177744459014539230459018388732330004858745652225,
    222517384155173271107967795089173838417201547580018673336155696090421221968849724450648018245913337374195607816312540397553067222939139595491808264264147305596638617815272113138762432389308418221618448127557707472890271859877780283258565469645757921471661734609107152024320844916634675046647563623718888365687013527224946263748660251854675715101358423299431798784202212437759045827238788174605450944060627345476241164658321159501894742650624026988005443849679966978604660235865428161531268910322397996539460218864188467622114305357941912939590796792185559241687143318766582529455467157602359574529⟩,
  ⟨399, 3, 1, 0,
    224251226747612836963620530614207395340303993182803207288202355315501753276943459417349156644564637591110255945026899982930818961279082918850463498778563298391015247879582286022558898761647054596102359424115549502177836535938471745808486879584292670193094049211438328855823489839007689136542635362310272495368851964667985800450245395550713791120567803428098022185086625920357108260799242553765117954352506209101222421308381638333871779450055755608489139963819041779035578422634311880941937953570359975653133536931805241554012908480565785658362273558948975865960040588698236344728737789389465258624002,
    112344555356153460765837638048624226447538180201033357376275561094158153704867250293582801666921804763061419182511380915730605401442312687501992766763792990280729063841880684699664002035646764200474199274792782137182103034314331859899514390172968889880906398732462475550463271383170918372909396730171602157506801464357546549934463270453546708309974175396924431913859996779824834183088442594242806255941110614529447402926141217115727926892078592726093540938241084767088066878351885091120705657005027978741248689840922432015323027717133484849770181019847318378211184105889769435635396066035580153136161⟩,
  ⟨400, 3, 1, 0,
    3591415774966128063607397937453462335118284960661168356936981353215988094226670425984692816537226300303305893888897706826137584600000480210300731886975449959953814853164703075001271874656462470192006488575874114317569531287120158787506899927726816193479760498542440312483716326665250248215719704857309742024969539409888190897411973147576960431697252690673965362228877344140508377856263803079959552237262705407828120665513400717474476454893210309739873277902243845522520846493670616305513432760464366187863608842287611948779673352825981955888766999317613304394108163530430345858393596750574113783874626,
    3588017917219958924182650164828218356435418256642906699092259684818563108769494405569348994963234325379320469650851687959399085935652509310747192659010094562013591823088247311646198934011033131719245894186732204859132751644351544625531387704889136093171360401834686440408268847821745130816730756591491331379368590833671203299980777413790861829132911358484615216351356766464767912977753328089887645871102015673212960530280900067396499247907912342652455418545028522038836116161383957451411934317512053369365912245257491359380622483593005928633610577953754784752338776150126956682308751382123993273270337⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem radixbatch398_400_checked : radixbatch398_400.all Certificate.verified = true := by
  decide +kernel

end FibRadixBatches

open A401899RadixAssembly A401899TransferCertificate A401899FiniteTable FibRadixBatches

private def certificateBatches : List (List Certificate) := [
  radixbatch003_019,
  radixbatch021_038,
  radixbatch039_056,
  radixbatch057_072,
  radixbatch073_089,
  radixbatch090_105,
  radixbatch107_122,
  radixbatch123_139,
  radixbatch140_155,
  radixbatch156_171,
  radixbatch172_187,
  radixbatch188_203,
  radixbatch204_219,
  radixbatch221_236,
  radixbatch237_252,
  radixbatch253_268,
  radixbatch269_284,
  radixbatch285_300,
  radixbatch301_316,
  radixbatch317_332,
  radixbatch333_348,
  radixbatch349_365,
  radixbatch366_381,
  radixbatch382_397,
  radixbatch398_400]

set_option maxHeartbeats 3200000 in
private theorem batch_checked (rows : List Certificate) (h : rows ∈ certificateBatches) :
    rows.all Certificate.verified = true := by
  simp only [certificateBatches, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact radixbatch003_019_checked
  · exact radixbatch021_038_checked
  · exact radixbatch039_056_checked
  · exact radixbatch057_072_checked
  · exact radixbatch073_089_checked
  · exact radixbatch090_105_checked
  · exact radixbatch107_122_checked
  · exact radixbatch123_139_checked
  · exact radixbatch140_155_checked
  · exact radixbatch156_171_checked
  · exact radixbatch172_187_checked
  · exact radixbatch188_203_checked
  · exact radixbatch204_219_checked
  · exact radixbatch221_236_checked
  · exact radixbatch237_252_checked
  · exact radixbatch253_268_checked
  · exact radixbatch269_284_checked
  · exact radixbatch285_300_checked
  · exact radixbatch301_316_checked
  · exact radixbatch317_332_checked
  · exact radixbatch333_348_checked
  · exact radixbatch349_365_checked
  · exact radixbatch366_381_checked
  · exact radixbatch382_397_checked
  · exact radixbatch398_400_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem lengths_checked :
    certificateBatches.flatMap (List.map Certificate.length) = ordinaryLengths :=
  by decide +kernel

theorem OMA.solution : OMA.R_oeis_a401899_R1.H4 := by
  intro n hn hhi hskip
  change {r : ℝ | transfer n r = 1} = if n ∈ [33,53,106] then {1} else ∅
  by_cases hex : n ∈ [33,53,106]
  · simpa [hex] using singleton_cases n hex
  · rw [if_neg hex]
    have hmem : n ∈ ordinaryLengths := List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hn, hskip, hex⟩⟩
    rw [← lengths_checked] at hmem
    obtain ⟨rows, hbatch, hlen⟩ := List.mem_flatMap.mp hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hlen
    exact c.classifies (List.all_eq_true.mp (batch_checked rows hbatch) c hc)
