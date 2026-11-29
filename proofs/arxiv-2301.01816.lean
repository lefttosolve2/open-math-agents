import OMAStatements.S_arxiv_2301_01816

open scoped BigOperators
open OMA.S_arxiv_2301_01816

namespace PositivityCounterexample

def parityMoment {A : Type} {R : Type} [One R] [Zero R] (w : List A) : R :=
  if w.length % 2 = 0 then 1 else 0

theorem parityPositive {A : Type} : Positive (parityMoment (A := A)) := by
  refine ⟨rfl, ?_⟩
  intro n w c
  let even (i : Fin n) : ℂ := if (w i).length % 2 = 0 then c i else 0
  let odd (i : Fin n) : ℂ := if (w i).length % 2 = 0 then 0 else c i
  have h i j : star (c i) * c j * parityMoment ((w i).reverse ++ w j) =
      star (even i) * even j + star (odd i) * odd j := by
    simp only [even, odd, parityMoment, List.length_append, List.length_reverse]
    split_ifs <;> try simp_all <;> omega
  have hs (f : Fin n → ℂ) :
      (∑ i, ∑ j, star (f i) * f j) = star (∑ i, f i) * (∑ j, f j) := by
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have heq : quadratic parityMoment w c =
      star (∑ i, even i) * (∑ j, even j) + star (∑ i, odd i) * (∑ j, odd j) := by
    simp only [quadratic, h, Finset.sum_add_distrib, hs]
  rw [heq]
  generalize (∑ i, even i) = e
  generalize (∑ i, odd i) = o
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg e.re, sq_nonneg e.im, sq_nonneg o.re, sq_nonneg o.im]
  · simp [Complex.add_im, Complex.mul_im, Complex.star_def]
    ring

theorem cumulantCast {k : ℕ} (kind : Kind) (f : List (Letter k) → ℤ)
    (n : ℕ) (w : List (Letter k)) :
    (↑(cumulant (R := ℤ) kind f n w) : ℂ) = cumulant kind (fun w => (f w : ℂ)) n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [cumulant, Int.cast_sub]
    congr 1
    change ((Int.castRingHom ℂ) (_ : ℤ)) = _
    simp [map_list_sum, List.map_map, Function.comp_def, map_list_prod, ih]

theorem mixedCast {k : ℕ} (kind : Kind) (f : Bool → List (Letter k) → ℤ)
    (w : List (ProductLetter k)) :
    (↑(mixedMoment (R := ℤ) kind f w) : ℂ) = mixedMoment kind (fun b w => (f b w : ℂ)) w := by
  unfold mixedMoment
  change ((Int.castRingHom ℂ) (_ : ℤ)) = _
  simp [map_list_sum, List.map_map, Function.comp_def, map_list_prod, cumulantCast]

def a (f : Bool) : ProductLetter 1 := (false,(f,0))
def b (f : Bool) : ProductLetter 1 := (true,(f,0))

def witness (i : Fin 3) : List (ProductLetter 1) :=
  if i = 0 then [a false, b false, a true]
  else if i = 1 then [a true, a true, b true]
  else [a true, b true, a false]

def expected (i j : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 1

theorem witnessValue : ∀ i j : Fin 3,
    mixedMoment .pureCrossing (fun _ => parityMoment (R := ℤ))
      ((witness i).reverse ++ witness j) = expected i j := by decide

def weight (i : Fin 3) : ℂ := if i = 1 then -1 else 1

end PositivityCounterexample

open PositivityCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2301_01816.main) := by
  intro h
  let pm : Bool → List (Letter 1) → ℤ := fun _ => parityMoment
  have hp : ∀ b : Bool, Positive (fun w : List (Letter 1) => (pm b w : ℂ)) := by
    intro b
    have he : (fun w : List (Letter 1) => (pm b w : ℂ)) = parityMoment := by
      funext w
      unfold pm parityMoment
      split <;> norm_num
    exact he.symm ▸ parityPositive
  let μ := mixedMoment .pureCrossing (fun b w => (pm b w : ℂ))
  obtain ⟨_, hc⟩ := h .pureCrossing 1 (fun b w => (pm b w : ℂ)) hp
  have hh : 0 ≤ (quadratic μ witness weight).re := (hc 3 witness weight).1
  have hval (i j : Fin 3) : μ ((witness i).reverse ++ witness j) = (expected i j : ℂ) := by
    unfold μ
    rw [← mixedCast]
    exact_mod_cast witnessValue i j
  have hn : quadratic μ witness weight = -1 := by
    simp only [quadratic, hval, Fin.sum_univ_three]
    norm_num [expected, weight, Fin.ext_iff, Complex.star_def]
  norm_num [hn] at hh
