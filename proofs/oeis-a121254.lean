import OMAStatements.S_oeis_a121254

/-!
Proof of Mathar's conjectures for A121254 (circuits of length 6 in the naphthalene strip).

* `cnt n s t d` (the multiplicity of `(t, d)` in `walks n s`) satisfies the transfer recursion
  `cnt_succ`; as integers it is the `n`-th iterate of the linear operator `stepOp` applied to the
  indicator `unitVec t` (`cnt_eq`), so `a n = Sum_t (stepOp^[n] (unitVec t)) t 6`.
* Certificate: the table `KT` lists the values of `stepOp^[i] (unitVec t)` on all weights `d ≤ 6`
  for `i ≤ 7` (packed in base `2^16`), checked step by step by `decide +kernel` (`KT_step`).
* The polynomial `x^2 (x - 1) (x^2 - 3x + 1)^2` annihilates every `unitVec t` on weights `≤ 6`
  (`annih_check`), and weights never decrease, so the counts satisfy the recurrence of order 7 of
  that polynomial (`rec7`). Hence the fourth-order difference `a(n+4) - 6a(n+3) + 11a(n+2) -
  6a(n+1) + a(n)` is constant from index 2 on, and its first values vanish (`diff_zero`).
* `A117202 n = n F(2n-1)` from `Sum_k C(n,k) F(k+r) = F(2n+r)` (`binom_fib`), and `4 n F(2n-1)`
  satisfies the same recurrence with the same first values; the g.f. follows coefficientwise.
-/

namespace OMA.Helpers.A121254

open OMA.S_oeis_a121254 Finset

/-- Multiplicity of `(t, d)` in `walks n s`. -/
def cnt (n : ℕ) (s t : Pair) (d : ℕ) : ℕ := (walks n s).count (t, d)

theorem count_shift (l : List (Pair × ℕ)) (w : ℕ) (t : Pair) (d : ℕ) :
    (l.map (fun v => (v.1, w + v.2))).count (t, d) = if w ≤ d then l.count (t, d - w) else 0 := by
  split_ifs with h
  · have hinj : Function.Injective (fun v : Pair × ℕ => (v.1, w + v.2)) := by
      intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1 (by omega)
    have e : (t, d) = (fun v : Pair × ℕ => (v.1, w + v.2)) (t, d - w) := by
      simp only [Prod.mk.injEq, true_and]; omega
    rw [e, List.count_map_of_injective _ _ hinj]
  · apply List.count_eq_zero_of_not_mem
    intro hm
    simp only [List.mem_map] at hm
    obtain ⟨v, -, hv⟩ := hm
    simp only [Prod.mk.injEq] at hv
    omega

theorem cnt_succ (n : ℕ) (s t : Pair) (d : ℕ) :
    cnt (n + 1) s t d =
      ((unitSteps s).map (fun u => if u.2 ≤ d then cnt n u.1 t (d - u.2) else 0)).sum := by
  unfold cnt
  rw [walks, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  exact count_shift _ _ _ _

/-- One step of the transfer operator on integer-valued tables. -/
def stepOp (X : Pair → ℕ → ℤ) : Pair → ℕ → ℤ := fun s d =>
  ((unitSteps s).map (fun u => if u.2 ≤ d then X u.1 (d - u.2) else 0)).sum

/-- The start table of the walks from `t`. -/
def unitVec (t : Pair) : Pair → ℕ → ℤ := fun s d => if s = t ∧ d = 0 then 1 else 0

theorem cnt_eq (n : ℕ) (t : Pair) : ∀ s d, (cnt n s t d : ℤ) = (stepOp^[n] (unitVec t)) s d := by
  induction n with
  | zero =>
    intro s d
    simp only [cnt, walks, List.count_singleton, Function.iterate_zero, id, unitVec]
    by_cases h : s = t ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [if_neg h]
      have : ((s, 0) == (t, d)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
        intro h'
        exact h ⟨h'.1, h'.2.symm⟩
      simp [this]
  | succ n ih =>
    intro s d
    rw [cnt_succ, Function.iterate_succ_apply', stepOp, Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    split_ifs
    · exact ih _ _
    · simp

/-- Linearity of `stepOp` on finite combinations. -/
theorem stepOp_lin (S : Finset ℕ) (q : ℕ → ℤ) (F : ℕ → Pair → ℕ → ℤ) :
    stepOp (fun s d => ∑ i ∈ S, q i * F i s d) = fun s d => ∑ i ∈ S, q i * stepOp (F i) s d := by
  funext s d
  simp only [stepOp]
  generalize unitSteps s = l
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
    congr 1
    split_ifs <;> simp

theorem iter_lin (n : ℕ) (S : Finset ℕ) (q : ℕ → ℤ) (F : ℕ → Pair → ℕ → ℤ) :
    stepOp^[n] (fun s d => ∑ i ∈ S, q i * F i s d) =
      fun s d => ∑ i ∈ S, q i * (stepOp^[n] (F i)) s d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, stepOp_lin]
    funext s d
    simp only [Function.iterate_succ_apply']

/-- Weights never decrease: a table vanishing on weights `≤ D` stays so. -/
theorem iter_vanish (D : ℕ) (n : ℕ) (X : Pair → ℕ → ℤ) (hX : ∀ s d, d ≤ D → X s d = 0) :
    ∀ s d, d ≤ D → (stepOp^[n] X) s d = 0 := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    intro s d hd
    rw [Function.iterate_succ_apply', stepOp]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨u, -, rfl⟩ := hx
    split_ifs
    · exact ih _ _ (by omega)
    · rfl
def KT : List (List (List ℕ)) := [
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
  [[158456325028528675187087900674, 0, 0, 1208925819614629174771712, 0, 0, 0, 0, 0, 0, 0, 0, 1208925819614629174771712, 0, 0, 1],
   [0, 18446744073709551616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0],
   [1208925819614629174706176, 0, 0, 79228162514264337593543950336, 0, 0, 0, 0, 0, 0, 0, 0, 79228162514264337593543950336, 0, 0, 1208925819614629174706176],
   [0, 0, 0, 0, 18446744073709551616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1208925819614629174706176, 0, 0, 18446744073709551616, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 36893488147419103232, 0, 0, 281474976710656, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1208925819614629174706176, 0, 0, 18446744073709551616, 0, 0, 0, 0],
   [1208925819614629174706176, 0, 0, 79228162514264337593543950336, 0, 0, 0, 0, 0, 0, 0, 0, 79228162514264337593543950336, 0, 0, 1208925819614629174706176],
   [0, 1208925819614629174706176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18446744073709551616, 0, 0],
   [0, 0, 1208925819614629174706176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18446744073709551616, 0],
   [1, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 1]],
  [[792281625142643375935439503365, 0, 0, 2417851639229258349608960, 0, 0, 0, 0, 0, 0, 0, 0, 2417851639229258349608960, 0, 0, 316912650057057350374175801347],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3626777458843887524118528, 0, 0, 158456325028528675187087900672, 0, 0, 0, 0, 0, 0, 0, 0, 158456325028528675187087900672, 0, 0, 2417851639229258349412352],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3626777458843887524118528, 0, 0, 158456325028528675187087900672, 0, 0, 0, 0, 0, 0, 0, 0, 158456325028528675187087900672, 0, 0, 2417851639229258349412352],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [316912650057057350374175801347, 0, 0, 1208925819614629174837248, 0, 0, 0, 0, 0, 0, 0, 0, 1208925819614629174837248, 0, 0, 158456325028528675187087900674]],
  [[3169126500570573503741758013453, 0, 0, 6044629098073145874055168, 0, 0, 0, 0, 0, 0, 0, 0, 6044629098073145874055168, 0, 0, 1584563250285286751870879006728],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [9671406556917033397649408, 0, 0, 396140812571321687967719751680, 0, 0, 0, 0, 0, 0, 0, 0, 396140812571321687967719751680, 0, 0, 6044629098073145873530880],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [9671406556917033397649408, 0, 0, 396140812571321687967719751680, 0, 0, 0, 0, 0, 0, 0, 0, 396140812571321687967719751680, 0, 0, 6044629098073145873530880],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1584563250285286751870879006728, 0, 0, 3626777458843887524446208, 0, 0, 0, 0, 0, 0, 0, 0, 3626777458843887524446208, 0, 0, 792281625142643375935439503365]],
  [[11250399077025535938283240947746, 0, 0, 15716035654990179272556544, 0, 0, 0, 0, 0, 0, 0, 0, 15716035654990179272556544, 0, 0, 6021340351084089657109340225557],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [25387442211907212668829696, 0, 0, 1029966112685436388716071354368, 0, 0, 0, 0, 0, 0, 0, 0, 1029966112685436388716071354368, 0, 0, 15716035654990179271180288],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [25387442211907212668829696, 0, 0, 1029966112685436388716071354368, 0, 0, 0, 0, 0, 0, 0, 0, 1029966112685436388716071354368, 0, 0, 15716035654990179271180288],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [6021340351084089657109340225557, 0, 0, 9671406556917033398501376, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033398501376, 0, 0, 3169126500570573503741758013453]],
  [[37237236381704238668965656658009, 0, 0, 41103477866897391943614464, 0, 0, 0, 0, 0, 0, 0, 0, 41103477866897391943614464, 0, 0, 20599322253708727774321427087415],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [66490920078804604608839680, 0, 0, 2693757525484987478180494311424, 0, 0, 0, 0, 0, 0, 0, 0, 2693757525484987478180494311424, 0, 0, 41103477866897391940009984],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [66490920078804604608839680, 0, 0, 2693757525484987478180494311424, 0, 0, 0, 0, 0, 0, 0, 0, 2693757525484987478180494311424, 0, 0, 41103477866897391940009984],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [20599322253708727774321427087415, 0, 0, 25387442211907212671057920, 0, 0, 0, 0, 0, 0, 0, 0, 25387442211907212671057920, 0, 0, 11250399077025535938283240947746]],
  [[117891505821225334339193398100201, 0, 0, 107594397945701996558286848, 0, 0, 0, 0, 0, 0, 0, 0, 107594397945701996558286848, 0, 0, 66551656511982043578576918282384],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [174085318024506601157689344, 0, 0, 7051306463769526045825411579904, 0, 0, 0, 0, 0, 0, 0, 0, 7051306463769526045825411579904, 0, 0, 107594397945701996548849664],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [174085318024506601157689344, 0, 0, 7051306463769526045825411579904, 0, 0, 0, 0, 0, 0, 0, 0, 7051306463769526045825411579904, 0, 0, 107594397945701996548849664],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [66551656511982043578576918282384, 0, 0, 66490920078804604614672384, 0, 0, 0, 0, 0, 0, 0, 0, 66490920078804604614672384, 0, 0, 37237236381704238668965656658009]],
  [[362072702690188022802495853036130, 0, 0, 281679715970208597731246080, 0, 0, 0, 0, 0, 0, 0, 0, 281679715970208597731246080, 0, 0, 207260873137315507144710974079353],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [455765033994715198864228352, 0, 0, 18460161865823590659295740428288, 0, 0, 0, 0, 0, 0, 0, 0, 18460161865823590659295740428288, 0, 0, 281679715970208597706539008],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [455765033994715198864228352, 0, 0, 18460161865823590659295740428288, 0, 0, 0, 0, 0, 0, 0, 0, 18460161865823590659295740428288, 0, 0, 281679715970208597706539008],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [207260873137315507144710974079353, 0, 0, 174085318024506601172959232, 0, 0, 0, 0, 0, 0, 0, 0, 174085318024506601172959232, 0, 0, 117891505821225334339193398100201]]]

/-- Entry `d` of the packed table: the value of `stepOp^[i] (unitVec t)` at `(s, d)`. -/
def K (i t s d : ℕ) : ℕ := (((KT.getD i []).getD t []).getD s 0) / 65536 ^ d % 65536

/-- One transfer step applied to the table `K i t`. -/
def Kstep (i t : ℕ) (s : Pair) (d : ℕ) : ℤ :=
  ((unitSteps s).map (fun u => if u.2 ≤ d then (K i t u.1 (d - u.2) : ℤ) else 0)).sum

theorem KT_zero : ∀ t s : Pair, ∀ d < 7, (K 0 t s d : ℤ) = unitVec t s d := by
  decide +kernel

theorem KT_step : ∀ i < 7, ∀ t s : Pair, ∀ d < 7, Kstep i t s d = (K (i + 1) t s d : ℤ) := by
  decide +kernel

theorem iter_K (i : ℕ) (hi : i ≤ 7) (t : Pair) :
    ∀ s d, d ≤ 6 → (stepOp^[i] (unitVec t)) s d = (K i t s d : ℤ) := by
  induction i with
  | zero =>
    intro s d hd
    exact (KT_zero t s d (by omega)).symm
  | succ i ih =>
    intro s d hd
    rw [Function.iterate_succ_apply', ← KT_step i (by omega) t s d (by omega), stepOp, Kstep]
    congr 1
    apply List.map_congr_left
    intro u _
    split_ifs
    · exact ih (by omega) _ _ (by omega)
    · rfl

/-- The coefficients of `x^2 (x - 1) (x^2 - 3x + 1)^2 = x^7 - 7x^6 + 17x^5 - 17x^4 + 7x^3 - x^2`. -/
def qc (i : ℕ) : ℤ := [0, 0, -1, 7, -17, 17, -7, 1].getD i 0

theorem annih_check : ∀ t s : Pair, ∀ d < 7,
    ∑ i ∈ range 8, qc i * (K i t s d : ℤ) = 0 := by
  decide +kernel

theorem annih (t : Pair) : ∀ s d, d ≤ 6 →
    (fun s d => ∑ i ∈ range 8, qc i * (stepOp^[i] (unitVec t)) s d) s d = 0 := by
  intro s d hd
  simp only
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [iter_K i (by simp at hi; omega) t s d hd])]
  exact annih_check t s d (by omega)

theorem f_eq (n : ℕ) : a n = ∑ t : Pair, (stepOp^[n] (unitVec t)) t 6 := by
  simp only [a, circuits]
  apply Finset.sum_congr rfl
  intro t _
  exact cnt_eq n t t 6

theorem rec7 (n : ℕ) : ∑ i ∈ range 8, qc i * a (n + i) = 0 := by
  simp only [f_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  have h := iter_vanish 6 n _ (annih t) t 6 le_rfl
  rw [iter_lin] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.iterate_add_apply]

theorem f_small : a 0 = 0 ∧ a 1 = 4 ∧ a 2 = 16 ∧ a 3 = 60 ∧ a 4 = 208 ∧ a 5 = 680 ∧
    a 6 = 2136 := by
  have h : ∀ i, i ≤ 7 → a i = ∑ t : Pair, (K i t t 6 : ℤ) := by
    intro i hi
    rw [f_eq]
    exact Finset.sum_congr rfl (fun t _ => iter_K i hi t t 6 le_rfl)
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega)]
  decide +kernel

/-- The fourth-order difference of the conjecture. -/
def dif (n : ℕ) : ℤ := a (n + 4) - 6 * a (n + 3) + 11 * a (n + 2) - 6 * a (n + 1) + a n

theorem diff_zero (n : ℕ) : dif n = 0 := by
  have key : ∀ m, dif (m + 3) = dif (m + 2) := by
    intro m
    have h := rec7 m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, qc] at h
    simp only [dif]
    norm_num at h
    rw [show m + 3 + 4 = m + 7 by ring, show m + 3 + 3 = m + 6 by ring,
      show m + 3 + 2 = m + 5 by ring, show m + 3 + 1 = m + 4 by ring,
      show m + 2 + 4 = m + 6 by ring, show m + 2 + 3 = m + 5 by ring,
      show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring]
    linarith
  have base : ∀ m, m ≤ 2 → dif m = 0 := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := f_small
    intro m hm
    interval_cases m <;> simp [dif, h0, h1, h2, h3, h4, h5, h6]
  induction n with
  | zero => exact base 0 (by omega)
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · exact base (n + 1) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [show m + 2 + 1 = m + 3 by omega, key m, ih]

theorem recurrence (n : ℕ) (hn : 5 ≤ n) :
    a n = 6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := diff_zero m
  simp only [dif] at h
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  linarith

/-- `Sum_{k ≤ n} C(n, k) F(k + r) = F(2n + r)`. -/
theorem binom_fib (n : ℕ) : ∀ r, ∑ k ∈ range (n + 1), n.choose k * Nat.fib (k + r) =
    Nat.fib (2 * n + r) := by
  induction n with
  | zero => intro r; simp
  | succ n ih =>
    intro r
    have hs := Finset.sum_choose_succ_mul (R := ℕ) (fun i _ => Nat.fib (i + r)) n
    simp only [Nat.cast_id] at hs
    rw [hs, ih r]
    have h2 : ∑ i ∈ range (n + 1), n.choose i * Nat.fib (i + 1 + r) =
        Nat.fib (2 * n + (r + 1)) := by
      rw [← ih (r + 1)]
      apply Finset.sum_congr rfl
      intro i _
      rw [show i + 1 + r = i + (r + 1) by ring]
    rw [h2, show 2 * (n + 1) + r = (2 * n + r) + 2 by ring, Nat.fib_add_two,
      show 2 * n + (r + 1) = 2 * n + r + 1 by ring]

theorem A117202_eq (m : ℕ) : A117202 (m + 1) = (m + 1) * Nat.fib (2 * m + 1) := by
  unfold A117202
  rw [Finset.sum_range_succ']
  simp only [zero_mul, mul_zero, add_zero, Nat.choose_zero_right]
  have h : ∀ j ∈ range (m + 1), (m + 1).choose (j + 1) * ((j + 1) * Nat.fib (j + 1)) =
      (m + 1) * (m.choose j * Nat.fib (j + 1)) := by
    intro j _
    have := (Nat.add_one_mul_choose_eq m j).symm
    calc (m + 1).choose (j + 1) * ((j + 1) * Nat.fib (j + 1))
        = ((m + 1).choose (j + 1) * (j + 1)) * Nat.fib (j + 1) := by ring
      _ = ((m + 1) * m.choose j) * Nat.fib (j + 1) := by rw [this]
      _ = (m + 1) * (m.choose j * Nat.fib (j + 1)) := by ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, binom_fib m 1]

theorem fib_four (j : ℕ) : (Nat.fib (j + 4) : ℤ) = 3 * Nat.fib (j + 2) - Nat.fib j := by
  have h1 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
  have h2 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
  have h3 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  push_cast [h1, h2, h3]
  ring

/-- The closed form `4 n F(2n - 1)`, with value 0 at 0. -/
def h (n : ℕ) : ℤ := if n = 0 then 0 else 4 * (n : ℤ) * Nat.fib (2 * n - 1)

theorem h_rec (n : ℕ) :
    h (n + 4) - 6 * h (n + 3) + 11 * h (n + 2) - 6 * h (n + 1) + h n = 0 := by
  rcases n with _ | m
  · simp [h]
    decide
  · simp only [h, show m + 1 + 4 ≠ 0 by omega, show m + 1 + 3 ≠ 0 by omega,
      show m + 1 + 2 ≠ 0 by omega, show m + 1 + 1 ≠ 0 by omega, show m + 1 ≠ 0 by omega,
      if_false]
    rw [show 2 * (m + 1 + 4) - 1 = (2 * m + 1) + 4 + 4 by omega,
      show 2 * (m + 1 + 3) - 1 = (2 * m + 1) + 4 + 2 by omega,
      show 2 * (m + 1 + 2) - 1 = (2 * m + 1) + 4 by omega,
      show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    have e1 := fib_four (2 * m + 1)
    have e2 := fib_four (2 * m + 1 + 2)
    have e3 := fib_four (2 * m + 1 + 4)
    rw [show 2 * m + 1 + 2 + 4 = 2 * m + 1 + 4 + 2 by ring,
      show 2 * m + 1 + 2 + 2 = 2 * m + 1 + 4 by ring] at e2
    rw [show 2 * m + 1 + 4 + 2 = 2 * m + 1 + 4 + 2 by ring] at e3
    rw [e3, e2, e1]
    push_cast
    ring

theorem a_eq_h (n : ℕ) : a n = h n := by
  obtain ⟨h0, h1, h2, h3, -⟩ := f_small
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n
      · rw [h0]; rfl
      · rw [h1]; simp [h]
      · rw [h2]; simp [h]; decide
      · rw [h3]; simp [h]; decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hd := diff_zero m
      have hr := h_rec m
      simp only [dif] at hd
      rw [ih (m + 3) (by omega), ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)] at hd
      linarith

theorem closed_form (n : ℕ) (hn : 1 ≤ n) : a n = 4 * (A117202 n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_h, A117202_eq, h, if_neg (by omega), show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  push_cast
  ring

open PowerSeries in
theorem series_eq :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - 3 * X + X ^ 2) ^ 2 =
      4 * X * (1 - 2 * X + 2 * X ^ 2) := by
  set F : ℕ → ℤ := fun n => if n = 0 then (0 : ℤ) else a n with hF
  have key : PowerSeries.mk F * (1 - 3 * X + X ^ 2) ^ 2 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 6 * (PowerSeries.mk F * X ^ 1) +
        C 11 * (PowerSeries.mk F * X ^ 2) - C 6 * (PowerSeries.mk F * X ^ 3) +
        C 1 * (PowerSeries.mk F * X ^ 4) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (4 * X * (1 - 2 * X + 2 * X ^ 2) : PowerSeries ℤ) =
      C 4 * X ^ 1 - C 8 * X ^ 2 + C 8 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  obtain ⟨h0, h1, h2, h3, -⟩ := f_small
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> simp only [coeff_C, hF, h0, h1, h2, h3] <;> norm_num [h0, h1, h2, h3]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have hd := diff_zero j
    simp only [dif] at hd
    by_cases hj : j = 0
    · subst hj
      simp only [coeff_C, hF] 
      norm_num [h0, h1, h2, h3]
      have := hd
      norm_num [h0] at this
      linarith
    · simp only [show 0 ≤ j + 4 by omega, show 1 ≤ j + 4 by omega, show 2 ≤ j + 4 by omega,
        show 3 ≤ j + 4 by omega, show 4 ≤ j + 4 by omega, if_true,
        show j + 4 - 0 = j + 4 by omega, show j + 4 - 1 = j + 3 by omega,
        show j + 4 - 2 = j + 2 by omega, show j + 4 - 3 = j + 1 by omega,
        show j + 4 - 4 = j by omega,
        show ¬ (j + 2 = 0) by omega, show ¬ (j + 1 = 0) by omega, show ¬ (j + 4 = 0) by omega,
        show ¬ (j + 3 = 0) by omega, hj, coeff_C, if_false, hF]
      linarith

end OMA.Helpers.A121254

theorem OMA.solution : type_of% @OMA.S_oeis_a121254.main :=
  ⟨OMA.Helpers.A121254.recurrence, OMA.Helpers.A121254.closed_form, OMA.Helpers.A121254.series_eq⟩
