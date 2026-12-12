import OMAStatements.S_mo_512085

/-!
# An exponential lower bound for the exact output of polygon dispersion

The input family has two tips and two rational samples on each of m
supporting lines. Spacing and a simultaneous perturbation force all
adjacent distances to be tight in an optimal alternating placement.
Eliminating each odd point gives quadratic equations for its neighbors.

A valuation on the reals making 5 small forces a coordinate of every
optimum to have degree at least 2^(m-1). The requested representation
writes a dense polynomial for that coordinate, hence cannot have
polynomial length. This concerns the precise output format in the
statement. It leaves approximation and succinct outputs open.
-/

namespace OMA.S_mo_512085

open Turing Turing.TM2

section

variable {K Λ σ : Type} {Γ : K → Type}

/-- A single TM2 step executes a whole statement, up to its next jump or halt. -/
private def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ => 0
  | .halt => 0

private theorem stack_growth [DecidableEq K] (k : K) (q : Stmt Γ Λ σ)
    (v : σ) (S : ∀ j, List (Γ j)) :
    ((stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push j f q ih =>
    rw [stepAux, pushes, Nat.add_comm (pushes q), ← Nat.add_assoc]
    refine (ih v (Function.update S j (f v :: S j))).trans (Nat.add_le_add_right ?_ _)
    by_cases e : k = j
    · subst j
      simp
    · rw [Function.update_of_ne e]
      exact Nat.le_add_right _ _
  | pop j f q ih =>
    rw [stepAux, pushes]
    refine (ih (f v (S j).head?) (Function.update S j (S j).tail)).trans
      (Nat.add_le_add_right ?_ _)
    by_cases e : k = j
    · subst j
      rw [Function.update_self, List.length_tail]
      exact Nat.sub_le _ _
    · rw [Function.update_of_ne e]
  | peek j f q ih => exact ih (f v (S j).head?) S
  | load f q ih => exact ih (f v) S
  | branch f q r ihq ihr =>
    rw [stepAux, pushes]
    cases f v
    · exact (ihr v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ihq v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => exact le_rfl

end

private noncomputable def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l => pushes (tm.m l)

private def outputLength (tm : FinTM2) : Option (TM2.Cfg tm.Γ tm.Λ tm.σ) → ℕ
  | none => 0
  | some c => (c.stk tm.k₁).length

private theorem step_growth (tm : FinTM2) (z : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) :
    outputLength tm (flip bind tm.step z) ≤ outputLength tm z + maxPushes tm := by
  let _ : Fintype tm.Λ := tm.ΛFin
  rcases z with _ | ⟨_ | l, v, S⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · have hl : pushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun i => pushes (tm.m i)) (Finset.mem_univ l)
    exact (stack_growth tm.k₁ (tm.m l) v S).trans (Nat.add_le_add_left hl _)

private theorem output_length_le (tm : FinTM2) (s : List (tm.Γ tm.k₀))
    (t : List (tm.Γ tm.k₁)) (m : ℕ) (h : TM2OutputsInTime tm s (some t) m) :
    t.length ≤ s.length + maxPushes tm * m := by
  change StateTransition.EvalsToInTime tm.step (initList tm s) (some (haltList tm t)) m at h
  have grow (n : ℕ) :
      outputLength tm ((flip bind tm.step)^[n] (some (initList tm s))) ≤
        s.length + maxPushes tm * n := by
    induction n with
    | zero =>
      have init_le (k : tm.K) : (TM2.Cfg.stk (initList tm s) k).length ≤ s.length := by
        by_cases e : k = tm.k₀
        · subst k
          simp [initList]
        · simp [initList, e]
      simpa only [Function.iterate_zero_apply, outputLength, Nat.mul_zero, Nat.add_zero] using
        init_le tm.k₁
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.add_assoc]
      exact (step_growth tm _).trans (Nat.add_le_add_right ih _)
  have hg := grow h.steps
  rw [h.evals_in_steps] at hg
  have final_len : outputLength tm (some (haltList tm t)) = t.length := by
    simp [outputLength, haltList]
  exact (final_len.ge.trans hg).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.steps_le_m) _)

/-- Any polynomial-time TM2 computation has polynomially bounded encoded output.
The linear term allows the input and output stacks to coincide. -/
theorem encoded_output_bound {α β A B : Type} {ea : α → List A} {eb : β → List B}
    {f : α → β} (h : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) :
    ∃ p : Polynomial ℕ, ∀ a : α, (eb (f a)).length ≤ p.eval (ea a).length := by
  obtain ⟨c⟩ := h
  refine ⟨Polynomial.X + Polynomial.C (maxPushes c.tm) * c.time, fun a => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C_mul]
  simpa only [List.length_map] using output_length_le c.tm _ _ _ (c.outputsFun a)

end OMA.S_mo_512085

namespace OMA.S_mo_512085

open Polynomial

private theorem coefficients_of_degree {r : RootDescription} {z : ℝ} {N : ℕ}
    (hr : Represents r z) (hN : 1 < N)
    (h : ∀ p : Polynomial ℚ, p ≠ 0 → p.natDegree < N → aeval z p ≠ 0) :
    N ≤ r.coefficients.length := by
  let q : Polynomial ℚ := ∑ j ∈ Finset.range r.coefficients.length,
    monomial j ((r.coefficients[j]?).getD 0 : ℚ)
  let p : Polynomial ℝ := ∑ j ∈ Finset.range r.coefficients.length,
    monomial j ((r.coefficients[j]?).getD 0 : ℝ)
  change z ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ) ∧ p.eval z = 0 ∧
    ∀ y ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ), p.eval y = 0 → y = z at hr
  have heval (y : ℝ) : aeval y q = p.eval y := by
    simp only [q, p, map_sum, aeval_monomial, map_intCast, eval_finsetSum, eval_monomial]
  have hq : q ≠ 0 := by
    intro hzero
    -- If all points are roots, uniqueness identifies z with the rational lower
    -- endpoint. This also covers descriptions with a singleton interval.
    have hz : (r.lower : ℝ) = z := by
      apply hr.2.2 _ ⟨le_rfl, hr.1.1.trans hr.1.2⟩
      rw [← heval, hzero, map_zero]
    apply h (X - C r.lower) (X_sub_C_ne_zero _) ((natDegree_X_sub_C_le _).trans_lt hN)
    rw [map_sub, aeval_X, aeval_C, ← hz]
    exact sub_self _
  have hdeg : q.natDegree ≤ r.coefficients.length := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_monomial_le _).trans (Finset.mem_range.mp hj).le
  exact le_of_not_gt fun hlt => h q hq (hdeg.trans_lt hlt) ((heval z).trans hr.2.1)

private theorem coefficient_bits (xs : List ℤ) :
    xs.length ≤ (xs.map encodeInt).flatten.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons, List.map_cons, List.flatten_cons, List.length_append,
      Nat.add_comm xs.length]
    have hx : 1 ≤ (encodeInt x).length := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.add_le_add hx ih

/-- A single high-degree coordinate forces a long encoding of the entire placement. -/
theorem placement_length_of_degree {c : PlacementCode} {d : RootDescription × RootDescription}
    {z : ℝ} {N : ℕ} (hd : d ∈ c) (hr : Represents d.1 z) (hN : 1 < N)
    (h : ∀ p : Polynomial ℚ, p ≠ 0 → p.natDegree < N → Polynomial.aeval z p ≠ 0) :
    N ≤ (encodePlacement c).length := by
  have hroot : N ≤ (encodeRoot d.1).length := by
    have hb := (coefficients_of_degree hr hN h).trans (coefficient_bits _)
    simp only [encodeRoot, List.length_append]
    exact ((hb.trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)
  have hm : encodeRoot d.1 ++ encodeRoot d.2 ∈
      c.map (fun p => encodeRoot p.1 ++ encodeRoot p.2) :=
    List.mem_map.mpr ⟨d, hd, rfl⟩
  have hs := (List.sublist_flatten_of_mem hm).length_le
  rw [List.length_append] at hs
  rw [encodePlacement, List.length_append]
  exact ((hroot.trans (Nat.le_add_right _ _)).trans hs).trans (Nat.le_add_left _ _)

end OMA.S_mo_512085

namespace OMA.S_mo_512085

/-- A common bound for both parts of a reduced rational. -/
def RatBound (x : ℚ) (B : ℕ) : Prop := x.num.natAbs ≤ B ∧ x.den ≤ B

namespace RatBound

variable {x y : ℚ} {A B : ℕ}

theorem mono (hx : RatBound x A) (h : A ≤ B) : RatBound x B :=
  ⟨hx.1.trans h, hx.2.trans h⟩

theorem intCast {n : ℤ} (hn : n.natAbs ≤ B) (hB : 1 ≤ B) : RatBound (n : ℚ) B :=
  ⟨hn, hB⟩

theorem natCast {n : ℕ} (hn : n ≤ B) (hB : 1 ≤ B) : RatBound (n : ℚ) B :=
  ⟨hn, hB⟩

/-- The common factor removed when reducing the fraction has absolute value at least one. -/
theorem intDiv {n d : ℤ} (hd : d ≠ 0) (hnB : n.natAbs ≤ B) (hdB : d.natAbs ≤ B) :
    RatBound ((n : ℚ) / d) B := by
  rw [← Rat.divInt_eq_div]
  generalize he : Rat.divInt n d = q
  rcases q with ⟨a, b, hb, hc⟩
  obtain ⟨r, hr, hn, hd'⟩ := Rat.divInt_num_den hd he
  rw [hn, Int.natAbs_mul] at hnB
  rw [hd', Int.natAbs_mul, Int.natAbs_natCast] at hdB
  have hp := Int.natAbs_pos.mpr hr
  exact ⟨(Nat.le_mul_of_pos_right a.natAbs hp).trans hnB,
    (Nat.le_mul_of_pos_right b hp).trans hdB⟩

theorem intDivNat {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hnB : n.natAbs ≤ B) (hdB : d ≤ B) :
    RatBound ((n : ℚ) / d) B := by
  rw [← Rat.mkRat_eq_div, ← Rat.divInt_ofNat, Rat.divInt_eq_div]
  exact intDiv (Int.natCast_ne_zero.mpr hd) hnB hdB

theorem neg (hx : RatBound x A) : RatBound (-x) A := by
  simpa only [RatBound, Rat.neg_num, Rat.neg_den, Int.natAbs_neg] using hx

theorem inv (hx : RatBound x A) : RatBound x⁻¹ A := by
  by_cases h : x.num = 0
  · have hA : 1 ≤ A := Nat.le_trans x.pos hx.2
    simp only [RatBound, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_sign,
      if_pos h, Nat.zero_mul]
    exact ⟨Nat.zero_le _, hA⟩
  · simpa only [RatBound, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_sign,
      if_neg h, Nat.one_mul, Int.natAbs_natCast] using And.intro hx.2 hx.1

theorem add (hx : RatBound x A) (hy : RatBound y B) :
    RatBound (x + y) (2 * (A * B)) := by
  rw [Rat.add_def', Rat.mkRat_eq_div, Nat.two_mul]
  refine intDivNat (Nat.mul_ne_zero x.den_nz y.den_nz) ?_ ?_
  · refine (Int.natAbs_add_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    rw [Nat.mul_comm y.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  · exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right _ _)

theorem sub (hx : RatBound x A) (hy : RatBound y B) :
    RatBound (x - y) (2 * (A * B)) := by
  rw [Rat.sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : RatBound x A) (hy : RatBound y B) : RatBound (x * y) (A * B) := by
  rw [Rat.mul_def', Rat.mkRat_eq_div]
  refine intDivNat (Nat.mul_ne_zero x.den_nz y.den_nz) ?_ (Nat.mul_le_mul hx.2 hy.2)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx.1 hy.1

theorem div (hx : RatBound x A) (hy : RatBound y B) : RatBound (x / y) (A * B) := by
  rw [Rat.div_def]
  exact hx.mul hy.inv

theorem pow (hx : RatBound x A) (k : ℕ) : RatBound (x ^ k) (A ^ k) := by
  simp only [RatBound, Rat.num_pow, Rat.den_pow, Int.natAbs_pow]
  exact ⟨Nat.pow_le_pow_left hx.1 k, Nat.pow_le_pow_left hx.2 k⟩

end RatBound

private theorem binary_length_le (n : ℕ) : (Nat.digits 2 n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hp := Nat.pos_of_ne_zero hn
    have hd := Nat.div_lt_self hp (show 1 < 2 by decide)
    rw [Nat.digits_def' (show 1 < 2 by decide) hp, List.length_cons]
    exact Nat.succ_le_of_lt ((ih _ hd).trans_lt hd)

private theorem encodeNat_length_le (n : ℕ) : (encodeNat n).length ≤ 2 * n + 1 := by
  simp only [encodeNat, List.length_append, List.length_replicate, List.length_map,
    List.length_cons, List.length_nil]
  have := binary_length_le n
  omega

private theorem encodeRat_length_le {x : ℚ} {B : ℕ} (hx : RatBound x B) :
    (encodeRat x).length ≤ 4 * B + 3 := by
  rw [encodeRat, List.length_append, encodeInt, List.length_cons]
  have hn := encodeNat_length_le x.num.natAbs
  have hd := encodeNat_length_le x.den
  obtain ⟨h₁, h₂⟩ := hx
  omega

private theorem vertices_length_le {vs : List (ℚ × ℚ)} {B : ℕ}
    (hv : ∀ v ∈ vs, RatBound v.1 B ∧ RatBound v.2 B) :
    (vs.map fun p => encodeRat p.1 ++ encodeRat p.2).flatten.length ≤
      vs.length * (8 * B + 6) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hx, hy⟩ := hv v List.mem_cons_self
    have h₁ := encodeRat_length_le hx
    have h₂ := encodeRat_length_le hy
    have htail := ih fun w hw => hv w (List.mem_cons_of_mem _ hw)
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

/-- A polynomial majorant suffices, so we may charge one bit per unit of magnitude
for the binary digits, including those in the vertex count. -/
theorem encoded_input_bound {I : Input} {k B : ℕ} (hk : I.vertices.length ≤ k)
    (hv : ∀ v ∈ I.vertices, RatBound v.1 B ∧ RatBound v.2 B) :
    (encodeInput I).length ≤ I.pointCount + 2 + k * (8 * B + 8) := by
  have hn := encodeNat_length_le I.vertices.length
  have hs := (vertices_length_le hv).trans (Nat.mul_le_mul_right _ hk)
  simp only [encodeInput, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  rw [Nat.mul_add k] at hs ⊢
  omega

end OMA.S_mo_512085

namespace BoundaryPacking

open Polynomial

private theorem eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, eval_add]
    exact Nat.add_le_add hp hq
  | monomial d c =>
    rw [eval_monomial, eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

/-- For bases at least two, the coefficient of each monomial can be absorbed
into its exponent. One extra power then suffices for each addition. -/
private theorem eval_le_power (p : Polynomial ℕ) :
    ∃ d : ℕ, ∀ m : ℕ, 2 ≤ m → p.eval m ≤ m ^ d := by
  induction p using Polynomial.induction_on' with
  | monomial d c =>
    refine ⟨c + d, fun m hm => ?_⟩
    rw [eval_monomial, Nat.pow_add]
    have hc : c < m ^ c := Nat.lt_pow_self hm
    exact Nat.mul_le_mul_right _ hc.le
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨(a + b).succ, fun m hm => ?_⟩
    have h₁ : p.eval m ≤ m ^ (a + b) :=
      (ha m hm).trans (Nat.pow_le_pow_of_le hm (Nat.le_add_right _ _))
    have h₂ : q.eval m ≤ m ^ (a + b) :=
      (hb m hm).trans (Nat.pow_le_pow_of_le hm (Nat.le_add_left _ _))
    rw [eval_add, Nat.pow_succ]
    have hs := Nat.add_le_add h₁ h₂
    rw [← Nat.mul_two] at hs
    exact hs.trans (Nat.mul_le_mul_left _ hm)

/-- An explicit witness suffices. At m = 2^k with k = 2^(d+1), we have
k*d + k ≤ k*k ≤ m, so m^d is strictly smaller than 2^(m-1). -/
theorem growth_contradiction (p q : Polynomial ℕ) (n : ℕ → ℕ)
    (hu : ∀ m : ℕ, 2 ≤ m → n m ≤ q.eval m)
    (hl : ∀ m : ℕ, 2 ≤ m → 2 ^ (m - 1) ≤ p.eval (n m)) : False := by
  obtain ⟨d, hd⟩ := eval_le_power (p.comp q)
  let k := 2 ^ (d + 1)
  have hk : (d + 1) + (d + 1) ≤ k := by
    dsimp only [k]
    rw [Nat.pow_succ, Nat.mul_two]
    have h : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact Nat.add_le_add h h
  have hsq : k * k ≤ 2 ^ k := by
    calc
      k * k = 2 ^ ((d + 1) + (d + 1)) := (Nat.pow_add 2 (d + 1) (d + 1)).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_of_le Nat.one_lt_two hk
  have hstep : k * d + k ≤ k * k := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left k (by omega)
  have hm : 2 ≤ 2 ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have he : 2 ^ (2 ^ k - 1) ≤ 2 ^ (k * d) := by
    rw [Nat.pow_mul]
    have h := hd (2 ^ k) hm
    rw [eval_comp] at h
    exact (hl _ hm).trans ((eval_mono_nat p (hu _ hm)).trans h)
  have := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp he
  omega

end BoundaryPacking

namespace BoundaryPacking

def weight (m : ℕ) : ℚ := 100000000 * (m : ℚ)^3
def bigK (m : ℕ) : ℚ := weight m * 100000 * (m : ℚ)^5
def centerQ (i : ℕ) : ℚ := 2 * (i : ℚ) - 1
def ar (i : ℕ) : ℚ := if i = 1 then 7 else 1
def br (i : ℕ) : ℚ := if i = 1 then 30 else 42/5 - ((i : ℚ) - 2)
def lr (m : ℕ) : ℚ := -42/5 + ((m : ℚ) - 1)

def lineA (m i : ℕ) : ℚ := (weight m * (-2 * centerQ i) + ar i) / (1 + bigK m)
def lineB (m i : ℕ) : ℚ :=
  (weight m * (1000 * (m : ℚ)^4 + centerQ i ^ 2) + br i) / (1 + bigK m)
def lenQ (m : ℕ) : ℚ := (bigK m * (2 * (m : ℚ)) + lr m) / (1 + bigK m)

def sampleQ (m i : ℕ) (t : ℚ) : ℚ × ℚ :=
  let x := centerQ i + t
  (x, lineA m i * x + lineB m i)

def polygonQ (m : ℕ) : List (ℚ × ℚ) :=
  (0,0) :: (lenQ m,0) :: (List.range m).flatMap fun j =>
    [sampleQ m (j+1) (-1/4), sampleQ m (j+1) (1/4)]

theorem polygon_size (m : ℕ) : (polygonQ m).length = 2*m + 2 := by
  have le (l : List ℕ) : (l.flatMap fun j =>
      [sampleQ m (j+1) (-1/4), sampleQ m (j+1) (1/4)]).length = 2*l.length := by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]; simp; omega
  unfold polygonQ
  rw [List.length_cons,List.length_cons,le,List.length_range]

end BoundaryPacking

namespace BoundaryPacking

open OMA.S_mo_512085 Polynomial

/-- Bounds on the length of the floor and on the two coordinates of every sample.
The operation `s` bounds heights under either addition or subtraction. Products
and quotients both use multiplication of bounds. -/
private def heightBounds {R : Type} [Semiring R] (m : R) : R × R × R :=
  let s := fun a b : R => 2 * (a * b)
  let w := 100000000 * m ^ 3
  let k := w * 100000 * m ^ 5
  let d := s 1 k
  let l := s (k * (2 * m)) (s (42 * 5) (s m 1)) * d
  let c := s (2 * m) 1
  let a := s (w * (2 * c)) 7 * d
  let b := s (w * s (1000 * m ^ 4) (c ^ 2)) (30 + s (42 * 5) (s m 2)) * d
  let x := s c 4
  (l, x, s (a * x) b)

private def vertexBound {R : Type} [Semiring R] (m : R) : R :=
  let t := heightBounds m
  1 + t.1 + t.2.1 + t.2.2

private theorem polygon_bound {m : ℕ} (hm : 2 ≤ m) :
    ∀ v ∈ polygonQ m, RatBound v.1 (vertexBound m) ∧ RatBound v.2 (vertexBound m) := by
  have h1 : RatBound 1 1 := ⟨le_rfl, le_rfl⟩
  have h2 : RatBound 2 2 := ⟨le_rfl, by decide⟩
  have h4 : RatBound 4 4 := ⟨le_rfl, by decide⟩
  have h5 : RatBound 5 5 := ⟨le_rfl, by decide⟩
  have h42 : RatBound 42 42 := ⟨le_rfl, by decide⟩
  have hm' : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm
  have hM := RatBound.natCast (le_refl m) hm'
  have hw := (show RatBound 100000000 100000000 from ⟨le_rfl, by decide⟩).mul (hM.pow 3)
  have hk := (hw.mul (show RatBound 100000 100000 from ⟨le_rfl, by decide⟩)).mul (hM.pow 5)
  have hd := h1.add hk
  have hl : RatBound (lenQ m) (heightBounds m).1 :=
    ((hk.mul (h2.mul hM)).add ((h42.neg.div h5).add (hM.sub h1))).div hd
  have hsum (l x y : ℕ) :
      1 ≤ 1 + l + x + y ∧ l ≤ 1 + l + x + y ∧
      x ≤ 1 + l + x + y ∧ y ≤ 1 + l + x + y := by omega
  obtain ⟨hzero, hlen, hleft, hright⟩ :=
    hsum (heightBounds m).1 (heightBounds m).2.1 (heightBounds m).2.2
  have hz : RatBound 0 (vertexBound m) := ⟨Nat.zero_le _, hzero⟩
  have sample (i : ℕ) (hi : i ≤ m) (t : ℚ) (ht : RatBound t 4) :
      RatBound (sampleQ m i t).1 (vertexBound m) ∧
      RatBound (sampleQ m i t).2 (vertexBound m) := by
    have hI := RatBound.natCast hi hm'
    have hc := (h2.mul hI).sub h1
    have har : RatBound (ar i) 7 := by
      unfold ar
      split
      · exact ⟨le_rfl, by decide⟩
      · exact h1.mono (by decide)
    have hbr : RatBound (br i) (30 + 2 * ((42 * 5) * (2 * (m * 2)))) := by
      unfold br
      split
      · exact (show RatBound 30 30 from ⟨le_rfl, by decide⟩).mono (Nat.le_add_right _ _)
      · exact ((h42.div h5).sub (hI.sub h2)).mono (Nat.le_add_left _ _)
    have ha := ((hw.mul (h2.neg.mul hc)).add har).div hd
    have hu := (show RatBound 1000 1000 from ⟨le_rfl, by decide⟩).mul (hM.pow 4)
    have hb := ((hw.mul (hu.add (hc.pow 2))).add hbr).div hd
    have hx : RatBound (sampleQ m i t).1 (heightBounds m).2.1 := hc.add ht
    have hy : RatBound (sampleQ m i t).2 (heightBounds m).2.2 := (ha.mul hx).add hb
    exact ⟨hx.mono hleft, hy.mono hright⟩
  intro v hv
  simp only [polygonQ, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hv
  rcases hv with rfl | rfl | ⟨j, hj, rfl | rfl⟩
  · exact ⟨hz, hz⟩
  · exact ⟨hl.mono hlen, hz⟩
  · exact sample (j + 1) hj (-1 / 4) (h1.neg.div h4)
  · exact sample (j + 1) hj (1 / 4) (h1.div h4)

/-- The constructed inputs have polynomial length, including the unary point count. -/
theorem family_size : ∃ p : Polynomial ℕ, ∀ m : ℕ, 2 ≤ m →
    (encodeInput (⟨polygonQ m, 2 * m + 1⟩ : Input)).length ≤ p.eval m := by
  refine ⟨2 * X + 1 + 2 + (2 * X + 2) * (8 * vertexBound X + 8), ?_⟩
  intro m hm
  have hv : (vertexBound (X : Polynomial ℕ)).eval m = vertexBound m := by
    simp only [vertexBound, heightBounds, eval_add, eval_mul, eval_pow, eval_one, eval_ofNat,
      eval_X]
  simp only [eval_add, eval_mul, eval_one, eval_ofNat, eval_X, hv]
  exact encoded_input_bound (I := ⟨polygonQ m, 2 * m + 1⟩) (polygon_size m).le (polygon_bound hm)

end BoundaryPacking

/-!
Spacing of a long, thin packing. A lower bound on the squared separation
comes from the alternating equally spaced comparison packing. The total
horizontal slack then bounds each individual vertical jump from below.
-/

namespace BoundaryPacking

noncomputable def spacingEpsilon (m : ℕ) : ℝ := 1 / (100 * (m : ℝ))
noncomputable def spacingT (m : ℕ) : ℝ := 1 / (100 * (m : ℝ) ^ 2)
noncomputable def spacingLo (m : ℕ) : ℝ := spacingEpsilon m * (1 - spacingT m)
noncomputable def spacingHi (m : ℕ) : ℝ := spacingEpsilon m * (1 + spacingT m)

/-- The smallness estimates needed below. -/
theorem spacing_parameters {m : ℕ} (hm : 2 ≤ m) :
    0 < spacingEpsilon m ∧ spacingEpsilon m ≤ 1 / 200 ∧
    0 < spacingT m ∧ spacingT m ≤ 1 / 100 ∧
    (↑(2*m : ℕ) : ℝ) * spacingT m ≤ 1 / 100 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm2 := mul_le_mul_of_nonneg_right hm' hm0.le
  have hm3 : 0 < 100 * (m : ℝ) ^ 2 := by linarith only [hm2, hm0]
  unfold spacingEpsilon spacingT
  refine ⟨div_pos (by norm_num) (by linarith only [hm0]), ?_,
    div_pos (by norm_num) hm3, ?_, ?_⟩
  · apply (div_le_iff₀ (by linarith only [hm0] : 0 < 100 * (m : ℝ))).2
    linarith only [hm']
  · apply (div_le_iff₀ hm3).2
    linarith only [hm2, hm']
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hm3).2
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hm2]

private theorem spacing_span {N : ℕ} {x : ℕ → ℝ} {g : ℝ}
    (hl : ∀ i, i < N → g ≤ x (i+1) - x i)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    ((j : ℝ) - (i : ℝ)) * g ≤ x j - x i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [Nat.cast_succ]
    linarith only [ih (by omega), hl j (by omega)]

private theorem spacing_sq {u v H : ℝ}
    (hu : 0 ≤ u ∧ u ≤ H) (hv : 0 ≤ v ∧ v ≤ H) :
    (u - v) ^ 2 ≤ H ^ 2 := by
  have h1 : 0 ≤ H - (u - v) := by linarith only [hu.2, hv.1]
  have h2 : 0 ≤ H + (u - v) := by linarith only [hu.1, hv.2]
  linarith only [mul_nonneg h1 h2]

private theorem spacing_gap {d g v e t : ℝ}
    (hd : 99/100 ≤ d) (hg : 0 ≤ g) (ht : 0 < t)
    (hv : v^2 ≤ (e*(1+t))^2)
    (hs : d^2 + (e*(1-t))^2 ≤ g^2 + v^2) :
    d - 5*t*e^2 ≤ g := by
  by_contra h
  have hp : 0 < d - g - 5*t*e^2 := by linarith only [not_le.mp h]
  have hq : 0 ≤ d + g - 4/5 := by linarith only [hg, hd]
  have hgd : 0 ≤ d - g := by
    linarith only [hp, mul_nonneg ht.le (sq_nonneg e)]
  linarith only [hp, mul_nonneg hgd hq, hv, hs]

private theorem spacing_jump {d g v e t E : ℝ}
    (he : 0 < e) (ht : t ≤ 1/100) (hd : 99/100 ≤ d) (hd' : d ≤ 101/100)
    (hE : 0 ≤ E) (hE' : E ≤ e^2/20) (hE'' : E ≤ 1/100)
    (hg : 0 ≤ g) (hg' : g ≤ d + E)
    (hs : d^2 + (e*(1-t))^2 ≤ g^2 + v^2) :
    3/4 * e < v ∨ 3/4 * e < -v := by
  have h1 : 0 ≤ d + E + g := by linarith only [hd, hE, hg]
  have h2 : 0 ≤ 3 - 2*d - E := by linarith only [hd', hE'']
  have h3 : 99/100*e ≤ e*(1-t) := by
    linarith only [mul_le_mul_of_nonneg_left ht he.le]
  have h4 : 0 ≤ e*(1-t) + 99/100*e := by linarith only [h3, he]
  by_contra hn
  have ha : 0 ≤ 3/4 * e - v := sub_nonneg.mpr (le_of_not_gt (fun h => hn (.inl h)))
  have hb : 0 ≤ 3/4 * e - -v := sub_nonneg.mpr (le_of_not_gt (fun h => hn (.inr h)))
  linarith only [hs, hE', mul_nonneg (sub_nonneg.mpr hg') h1, mul_nonneg hE h2,
    mul_nonneg (sub_nonneg.mpr h3) h4, mul_nonneg ha hb, mul_pos he he]

private theorem spacing_alternates {N : ℕ} {y : ℕ → ℝ} {e : ℝ}
    (he : 0 < e) (hy : ∀ i, i ≤ N → 0 ≤ y i ∧ y i ≤ 101/100 * e)
    (h0 : y 0 < 2/5 * e)
    (hj : ∀ i, i < N → 3/4 * e < y (i+1) - y i ∨ 3/4 * e < -(y (i+1) - y i)) :
    ∀ j, j ≤ N → (j % 2 = 0 → y j < 2/5 * e) ∧
      (j % 2 = 1 → 3/5 * e < y j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ => h0, by omega⟩
  | succ j ih =>
    intro hj'
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    have hleft := hy j (by omega)
    have hright := hy (j+1) hj'
    constructor
    · intro h
      have hprev := hhi (by omega)
      rcases hj j hj' with ha | ha
      · linarith only [ha, he, hprev, hright.2]
      · linarith only [ha, he, hleft.2]
    · intro h
      have hprev := hlo (by omega)
      rcases hj j hj' with ha | ha
      · linarith only [ha, he, hleft.1]
      · linarith only [ha, he, hprev, hright.1]

/-- Subtracting a common lower bound from each gap leaves only a total
of Nδ to distribute, including both margins at the ends. -/
private theorem spacing_offsets {N : ℕ} {x : ℕ → ℝ} {d L δ E : ℝ}
    (hL : |L - (N : ℝ)| ≤ 1/100)
    (hx : ∀ i, i ≤ N → 0 ≤ x i ∧ x i ≤ L)
    (hd : (N : ℝ) * d = L) (hδ : 0 ≤ δ) (hE : E = (N : ℝ) * δ)
    (hE' : E ≤ 1/100) (hg : ∀ i, i < N → d - δ ≤ x (i+1) - x i) :
    x 0 ≤ E ∧ (∀ j, j ≤ N → |x j - (j : ℝ)| ≤ 1/10) ∧
    (∀ i, i < N → x (i+1) - x i ≤ d + E) := by
  have hb : ∀ j, j ≤ N → 0 ≤ x j - (j : ℝ) * (d - δ) ∧
      x j - (j : ℝ) * (d - δ) ≤ E := by
    intro j hj
    have hleft := spacing_span hg 0 j (Nat.zero_le _) hj
    rw [Nat.cast_zero] at hleft
    have hright := spacing_span hg j N hj le_rfl
    exact ⟨by linarith only [hleft, (hx 0 (Nat.zero_le N)).1],
      by linarith only [hright, (hx N le_rfl).2, hd, hE]⟩
  refine ⟨by simpa using (hb 0 (Nat.zero_le N)).2, ?_, ?_⟩
  · intro j hj
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    have hjδ := mul_le_mul_of_nonneg_right hjN hδ
    obtain ⟨h1,h2⟩ := abs_le.mp hL
    obtain ⟨h3,h4⟩ := hb j hj
    apply abs_le.mpr
    rcases le_total d 1 with hd' | hd'
    · have hm := mul_le_mul_of_nonneg_right hjN (sub_nonneg.mpr hd')
      have hp := mul_nonneg hj0 (sub_nonneg.mpr hd')
      constructor
      · linarith only [hm, h3, hjδ, hd, hE, hE', h1]
      · linarith only [hp, h4, mul_nonneg hj0 hδ, hE']
    · have hm := mul_le_mul_of_nonneg_right hjN (sub_nonneg.mpr hd')
      have hp := mul_nonneg hj0 (sub_nonneg.mpr hd')
      constructor
      · linarith only [hp, h3, hjδ, hE, hE']
      · linarith only [hm, h4, mul_nonneg hj0 hδ, hd, hE', h2]
  · intro i hi
    have h := (hb (i+1) hi).2
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith only [h, (hb i hi.le).1, hδ]

/-- Ordered points that match the alternating grid's separation are close
to their nominal columns and alternate between low and high points. -/
theorem spacing {m : ℕ} {L : ℝ} {x y : ℕ → ℝ}
    (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100)
    (hx : ∀ i, i ≤ 2*m → 0 ≤ x i ∧ x i ≤ L)
    (hy : ∀ i, i ≤ 2*m → 0 ≤ y i ∧ y i ≤ spacingHi m)
    (hord : ∀ i, i < 2*m → x i ≤ x (i+1))
    (hcap : y 0 ≤ x 0)
    (hdist : ∀ i, i < 2*m → (L / ↑(2*m : ℕ))^2 + spacingLo m ^ 2 ≤
      (x (i+1) - x i)^2 + (y (i+1) - y i)^2) :
    (∀ j, j ≤ 2*m → |x j - (j : ℝ)| ≤ 1/10) ∧
    (∀ i, i < 2*m → 9/10 ≤ x (i+1) - x i) ∧
    (∀ j, j ≤ 2*m → (j % 2 = 0 → y j < 2/5 * spacingEpsilon m) ∧
      (j % 2 = 1 → 3/5 * spacingEpsilon m < y j)) := by
  obtain ⟨he, he', ht, ht', hnt⟩ := spacing_parameters hm
  let d := L / ↑(2*m : ℕ)
  let δ := 5 * spacingT m * spacingEpsilon m ^ 2
  let E := (↑(2*m : ℕ) : ℝ) * δ
  have hn : (1 : ℝ) ≤ ↑(2*m : ℕ) := by
    exact_mod_cast (show 1 ≤ 2*m by omega)
  have hn0 : (0 : ℝ) < ↑(2*m : ℕ) := by linarith only [hn]
  have hdeq : (↑(2*m : ℕ) : ℝ) * d = L := mul_div_cancel₀ _ hn0.ne'
  have hd : 99/100 ≤ d := by
    apply (le_div_iff₀ hn0).2
    linarith only [hn, (abs_le.mp hL).1]
  have hd' : d ≤ 101/100 := by
    apply (div_le_iff₀ hn0).2
    linarith only [hn, (abs_le.mp hL).2]
  have hδ : 0 ≤ δ := mul_nonneg (by linarith only [ht]) (sq_nonneg _)
  have hE : 0 ≤ E := mul_nonneg hn0.le hδ
  have hE' : E ≤ spacingEpsilon m ^ 2 / 20 := by
    unfold E δ
    linarith only [mul_le_mul_of_nonneg_right hnt (sq_nonneg (spacingEpsilon m))]
  have hEs : E ≤ spacingEpsilon m / 4000 := by
    linarith only [hE', mul_le_mul_of_nonneg_right he' he.le]
  have hE'' : E ≤ 1/100 := by linarith only [hEs, he']
  have hg : ∀ i, i < 2*m → d - δ ≤ x (i+1) - x i := by
    intro i hi
    exact spacing_gap (e := spacingEpsilon m) hd (sub_nonneg.mpr (hord i hi))
      ht (spacing_sq (hy (i+1) hi) (hy i hi.le)) (hdist i hi)
  obtain ⟨h0, hoff, hu⟩ := spacing_offsets hL hx hdeq hδ (E := E) rfl hE'' hg
  refine ⟨hoff, ?_, ?_⟩
  · intro i hi
    have hδ' : δ ≤ E := by
      unfold E
      linarith only [mul_le_mul_of_nonneg_right hn hδ]
    linarith only [hg i hi, hd, hδ', hE'']
  · apply spacing_alternates he
    · intro i hi
      refine ⟨(hy i hi).1, (hy i hi).2.trans ?_⟩
      unfold spacingHi
      linarith only [mul_le_mul_of_nonneg_left ht' he.le]
    · linarith only [hcap, h0, hEs, he]
    · intro i hi
      exact spacing_jump he ht' hd hd' hE hE' hE'' (sub_nonneg.mpr (hord i hi))
        (hu i hi) (hdist i hi)

/-- A spacing upper bound using only ordering and the enclosing strip. -/
theorem spacing_upper {m : ℕ} {L s : ℝ} {x y : ℕ → ℝ}
    (hm : 2 ≤ m)
    (hx : ∀ i, i ≤ 2*m → 0 ≤ x i ∧ x i ≤ L)
    (hy : ∀ i, i ≤ 2*m → 0 ≤ y i ∧ y i ≤ spacingHi m)
    (hord : ∀ i, i < 2*m → x i ≤ x (i+1))
    (hs : ∀ i, i < 2*m → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2) :
    s ≤ (L / ↑(2*m : ℕ))^2 + spacingHi m ^ 2 := by
  let d := L / ↑(2*m : ℕ)
  have hn : 0 < 2*m := by omega
  have hn' : (0 : ℝ) < ↑(2*m : ℕ) := by exact_mod_cast hn
  have hdeq : (↑(2*m : ℕ) : ℝ) * d = L := mul_div_cancel₀ _ hn'.ne'
  change s ≤ d^2 + spacingHi m ^ 2
  by_contra h
  have hg : ∀ i, i < 2*m → d < x (i+1) - x i := by
    intro i hi
    by_contra h'
    have hg' := le_of_not_gt h'
    have ha : 0 ≤ d + (x (i+1) - x i) := by linarith only [hg', hord i hi]
    have hb := mul_nonneg (sub_nonneg.mpr hg') ha
    linarith only [not_le.mp h, hs i hi, hb, spacing_sq (hy (i+1) hi) (hy i hi.le)]
  have hl : ∀ i, i < 2*m → d ≤ x (i+1) - x i := fun i hi => (hg i hi).le
  have htail := spacing_span hl 1 (2*m) hn le_rfl
  rw [Nat.cast_one] at htail
  linarith only [htail, hg 0 hn, (hx 0 hn.le).1, (hx (2*m) le_rfl).2, hdeq]

end BoundaryPacking

/-!
The roof is the lower envelope of perturbations of tangents to a concave
quadratic. The estimates below allow quarter-unit windows, leaving room
around the tenth-unit windows guaranteed by the spacing argument.
-/

namespace BoundaryPacking

noncomputable def roofC (m : ℕ) : ℝ := 1 / (100000 * (m : ℝ)^5)

theorem roofC_pos {m : ℕ} (hm : 2 ≤ m) : 0 < roofC m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold roofC
  exact div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos (by linarith only [hm']) _))

theorem roof_scale {m : ℕ} (hm : 2 ≤ m) :
    10 * (m : ℝ)^2 * roofC m = spacingEpsilon m * spacingT m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith only [hm']
  unfold roofC spacingEpsilon spacingT
  rw [← mul_div_assoc, div_mul_div_comm]
  have h₁ : 100000 * (m : ℝ)^5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm0)
  have h₂ : 100 * (m : ℝ) * (100 * (m : ℝ)^2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hm0) (mul_ne_zero (by norm_num) (pow_ne_zero _ hm0))
  apply (div_eq_div_iff h₁ h₂).2
  ring

private theorem roof_center {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    1 ≤ 2*(i : ℝ)-1 ∧ 2*(i : ℝ)-1 ≤ 2*(m : ℝ)-1 := by
  have h : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h' : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
  constructor <;> linarith only [h, h']

/-- The two coefficient errors together move the line by at most c. -/
private theorem roof_error {M c a b v e x : ℝ}
    (hM : 2 ≤ M) (hx : 0 ≤ x) (hx' : x ≤ 3*M)
    (ha : |a + 2*c*v| < c/(10*M)) (hb : |b - (e+c*v^2)| < c/(10*M)) :
    |a*x+b - (e-c*x^2+c*(x-v)^2)| ≤ c := by
  have hδ : 0 ≤ c/(10*M) := (abs_nonneg _).trans ha.le
  have heq : 10*M*(c/(10*M)) = c := mul_div_cancel₀ _ (by linarith only [hM])
  have hsum : (x+1)*(c/(10*M)) ≤ c := by
    exact (mul_le_mul_of_nonneg_right
      (show x+1 ≤ 10*M by linarith only [hx', hM]) hδ).trans_eq heq
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
  apply abs_le.mpr
  exact ⟨by linarith only [hsum, mul_le_mul_of_nonneg_right ha₁.le hx, hb₁],
    by linarith only [hsum, mul_le_mul_of_nonneg_right ha₂.le hx, hb₂]⟩

variable {m i j : ℕ} {a b : ℕ → ℝ} {L x : ℝ}

theorem roof_slope (hm : 2 ≤ m)
    (ha : ∀ k, 1 ≤ k → k ≤ m →
      |a k + 2*roofC m*(2*(k : ℝ)-1)| < roofC m/(10*(m : ℝ)))
    (hi : 1 ≤ i) (him : i ≤ m) : |a i| ≤ 1 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc := roofC_pos hm
  obtain ⟨he, he', _, ht, _⟩ := spacing_parameters hm
  have hsmall : 10 * (m : ℝ)^2 * roofC m ≤ 1 := by
    rw [roof_scale hm]
    linarith only [he', mul_le_mul_of_nonneg_left ht he.le]
  have hv := roof_center hi him
  have hvlo : 0 ≤ 2*(i : ℝ)-1 := by linarith only [hv.1]
  have hvhi : 1 + 2*(2*(i : ℝ)-1) ≤ 10*(m : ℝ)^2 := by
    linarith only [hv.2, hm', sq_nonneg ((m : ℝ)-1)]
  have hδ : roofC m / (10*(m : ℝ)) ≤ roofC m := by
    apply (div_le_iff₀ (by linarith only [hm'] : 0 < 10*(m : ℝ))).2
    linarith only [hc, mul_le_mul_of_nonneg_left hm' hc.le]
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (ha i hi him)
  have hmax := (mul_le_mul_of_nonneg_right hvhi hc.le).trans hsmall
  exact abs_le.mpr ⟨by linarith only [h₁, hδ, hmax],
    by linarith only [h₂, hδ, hmax, mul_nonneg hc.le hvlo]⟩

theorem roof_bounds (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100)
    (ha : ∀ k, 1 ≤ k → k ≤ m →
      |a k + 2*roofC m*(2*(k : ℝ)-1)| < roofC m/(10*(m : ℝ)))
    (hb : ∀ k, 1 ≤ k → k ≤ m →
      |b k - (spacingEpsilon m + roofC m*(2*(k : ℝ)-1)^2)| < roofC m/(10*(m : ℝ)))
    (hi : 1 ≤ i) (him : i ≤ m) (hx : 0 ≤ x) (hxL : x ≤ L) :
    spacingLo m ≤ a i*x+b i ∧ a i*x+b i ≤ spacingHi m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc := roofC_pos hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ)^2 := by
    linarith only [hm', sq_nonneg ((m : ℝ)-1)]
  rw [Nat.cast_mul, Nat.cast_ofNat] at hL
  have hx' : x ≤ 3*(m : ℝ) := by linarith only [hxL, (abs_le.mp hL).2, hm']
  obtain ⟨hl, hu⟩ := abs_le.mp (roof_error hm' hx hx' (ha i hi him) (hb i hi him))
  obtain ⟨hv, hv'⟩ := roof_center hi him
  have hs (z : ℝ) (h : -(3*(m : ℝ)) ≤ z) (h' : z ≤ 3*(m : ℝ)) :
      roofC m*z^2 ≤ roofC m*(9*(m : ℝ)^2) := by
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    linarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
  have hsx := hs x (by linarith only [hx, hm']) hx'
  have hsv := hs (x-(2*(i : ℝ)-1)) (by linarith only [hx, hm', hv'])
    (by linarith only [hx', hv])
  have hslack := mul_le_mul_of_nonneg_left hm2 hc.le
  unfold spacingLo spacingHi
  constructor
  · linarith only [roof_scale hm, hl, hsx, hslack,
      mul_nonneg hc.le (sq_nonneg (x-(2*(i : ℝ)-1)))]
  · linarith only [roof_scale hm, hu, hsv, hslack, mul_nonneg hc.le (sq_nonneg x)]

theorem roof_caps (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100)
    (hi : 1 ≤ i) (him : i ≤ m) (hxwin : |x-(2*(i : ℝ)-1)| ≤ 1/4) :
    spacingHi m < x ∧ spacingHi m < L-x := by
  obtain ⟨he, he', _, ht, _⟩ := spacing_parameters hm
  have hH : spacingHi m ≤ 1/100 := by
    unfold spacingHi
    linarith only [he', mul_le_mul_of_nonneg_left ht he.le]
  obtain ⟨hv, hv'⟩ := roof_center hi him
  rw [Nat.cast_mul, Nat.cast_ofNat] at hL
  exact ⟨by linarith only [hH, hv, (abs_le.mp hxwin).1],
    by linarith only [hH, hv', (abs_le.mp hxwin).2, (abs_le.mp hL).1]⟩

theorem roof_strict (hm : 2 ≤ m)
    (ha : ∀ k, 1 ≤ k → k ≤ m →
      |a k + 2*roofC m*(2*(k : ℝ)-1)| < roofC m/(10*(m : ℝ)))
    (hb : ∀ k, 1 ≤ k → k ≤ m →
      |b k - (spacingEpsilon m + roofC m*(2*(k : ℝ)-1)^2)| < roofC m/(10*(m : ℝ)))
    (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hij : i ≠ j) (hxwin : |x-(2*(i : ℝ)-1)| ≤ 1/4) :
    a i*x+b i < a j*x+b j := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc := roofC_pos hm
  obtain ⟨hv, hv'⟩ := roof_center hi him
  obtain ⟨hl, hu⟩ := abs_le.mp hxwin
  have hx : 0 ≤ x := by linarith only [hl, hv]
  have hx' : x ≤ 3*(m : ℝ) := by linarith only [hu, hv', hm']
  have hei := (abs_le.mp (roof_error hm' hx hx' (ha i hi him) (hb i hi him))).2
  have hej := (abs_le.mp (roof_error hm' hx hx' (ha j hj hjm) (hb j hj hjm))).1
  have hnear : (x-(2*(i : ℝ)-1))^2 ≤ 1/16 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have hfar : 3 ≤ (x-(2*(j : ℝ)-1))^2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith only [hu, h', sq_nonneg (x-(2*(j : ℝ)-1)+2)]
    · have h' : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith only [hl, h', sq_nonneg (x-(2*(j : ℝ)-1)-2)]
  linarith only [hei, hej, hc, mul_le_mul_of_nonneg_left hnear hc.le,
    mul_le_mul_of_nonneg_left hfar hc.le]

end BoundaryPacking

/-!
Each rational parameter is a weighted average of a target real value
and the residue used for the valuation argument. The common denominator
absorbs even a quadratic bound on the distance between those two values.
-/

namespace BoundaryPacking

private theorem weight_identity {m : ℕ} (hm : 2 ≤ m) :
    (bigK m : ℝ) * roofC m = (weight m : ℝ) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h : 100000*(m : ℝ)^5 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (by linarith only [hm']))
  unfold bigK roofC
  push_cast
  rw [mul_assoc (weight m : ℝ) 100000, mul_assoc, mul_div_cancel₀ _ h, mul_one]

private theorem small_curvature {m : ℕ} (hm : 2 ≤ m) : roofC m ≤ 1/100 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ)^2 := by
    linarith only [hm', sq_nonneg ((m : ℝ)-1)]
  obtain ⟨he, he', _, ht, _⟩ := spacing_parameters hm
  linarith only [roof_scale hm, he', mul_le_mul_of_nonneg_left ht he.le,
    mul_le_mul_of_nonneg_right hm2 (roofC_pos hm).le]

private theorem weighted_close {m : ℕ} (hm : 2 ≤ m) {r x : ℝ}
    (hr : |r-x| ≤ 100*(m : ℝ)^2) :
    |((bigK m : ℝ)*x+r)/(1+(bigK m : ℝ))-x| < roofC m/(10*(m : ℝ)) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h₁ : 0 < 10*(m : ℝ) := by linarith only [hm']
  have h₂ : 0 < 1+(bigK m : ℝ) := by
    unfold bigK weight
    push_cast
    positivity
  have hscale : roofC m/(10*(m : ℝ))*(bigK m : ℝ) = 10000000*(m : ℝ)^2 := by
    rw [div_mul_eq_mul_div₀, mul_comm (roofC m), weight_identity hm]
    apply (div_eq_iff h₁.ne').2
    unfold weight
    push_cast
    ring
  rw [div_sub' h₂.ne', show (bigK m : ℝ)*x+r-(1+(bigK m : ℝ))*x = r-x by ring,
    abs_div, abs_of_pos h₂]
  apply (div_lt_iff₀ h₂).2
  linarith only [hr, hscale, div_pos (roofC_pos hm) h₁, sq_nonneg (m : ℝ)]

theorem length_close {m : ℕ} (hm : 2 ≤ m) : |(lenQ m : ℝ) - ↑(2*m : ℕ)| ≤ 1/100 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr : |(lr m : ℝ) - 2*(m : ℝ)| ≤ 100*(m : ℝ)^2 := by
    unfold lr
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [hm', sq_nonneg ((m : ℝ)-1)]
  unfold lenQ
  push_cast
  refine (weighted_close hm hr).le.trans ?_
  apply (div_le_iff₀ (by linarith only [hm'] : 0 < 10*(m : ℝ))).2
  linarith only [small_curvature hm, hm']

theorem lines_close {m : ℕ} (hm : 2 ≤ m) :
    (∀ i, 1 ≤ i → i ≤ m →
      |(lineA m i : ℝ) + 2*roofC m*(2*(i : ℝ)-1)| < roofC m/(10*(m : ℝ))) ∧
    (∀ i, 1 ≤ i → i ≤ m →
      |(lineB m i : ℝ) - (spacingEpsilon m + roofC m*(2*(i : ℝ)-1)^2)| <
        roofC m/(10*(m : ℝ))) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : (m : ℝ) ≤ (m : ℝ)^2 := by
    linarith only [hm', sq_nonneg ((m : ℝ)-1)]
  have hc := roofC_pos hm
  have hc' : roofC m ≤ 1 := by linarith only [small_curvature hm]
  constructor
  · intro i hi him
    have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have him' : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
    have hv : 0 ≤ 2*(i : ℝ)-1 := by linarith only [hi']
    have ha : (weight m : ℝ)*(-2*(2*(i : ℝ)-1)) =
        (bigK m : ℝ)*(-(2*roofC m*(2*(i : ℝ)-1))) := by
      rw [← weight_identity hm]
      ring
    rw [← sub_neg_eq_add (lineA m i : ℝ)]
    unfold lineA centerQ
    push_cast
    rw [ha]
    apply weighted_close hm
    have hr : 1 ≤ (ar i : ℝ) ∧ (ar i : ℝ) ≤ 7 := by
      unfold ar
      split <;> norm_num
    apply abs_le.mpr
    constructor <;> linarith only [hr.1, hr.2, hm2, hm', him', mul_nonneg hc.le hv,
      mul_le_mul_of_nonneg_right hc' hv]
  · intro i hi him
    have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have him' : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
    have heq : spacingEpsilon m = 1000*(m : ℝ)^4 * roofC m := by
      have hm0 : (m : ℝ) ≠ 0 := by linarith only [hm']
      have h₁ : 100*(m : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hm0
      have h₂ : 100000*(m : ℝ)^5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm0)
      unfold spacingEpsilon roofC
      rw [← mul_div_assoc]
      apply (div_eq_div_iff h₁ h₂).2
      ring
    have hb : (weight m : ℝ)*(1000*(m : ℝ)^4 + (2*(i : ℝ)-1)^2) =
        (bigK m : ℝ)*(spacingEpsilon m + roofC m*(2*(i : ℝ)-1)^2) := by
      rw [← weight_identity hm, heq]
      ring
    unfold lineB centerQ
    push_cast
    rw [hb]
    apply weighted_close hm
    have hr : -(m : ℝ) ≤ (br i : ℝ) ∧ (br i : ℝ) ≤ 30 := by
      unfold br
      split
      · push_cast
        constructor <;> linarith only [hm']
      · push_cast
        constructor <;> linarith only [hi', him']
    have hv : (2*(i : ℝ)-1)^2 ≤ 4*(m : ℝ)^2 := by
      have h₁ : 0 ≤ 2*(m : ℝ)-(2*(i : ℝ)-1) := by linarith only [him']
      have h₂ : 0 ≤ 2*(m : ℝ)+(2*(i : ℝ)-1) := by linarith only [hm', hi']
      linarith only [mul_nonneg h₁ h₂]
    have hv' := sq_nonneg (2*(i : ℝ)-1)
    obtain ⟨he, he', _⟩ := spacing_parameters hm
    apply abs_le.mpr
    constructor <;> linarith only [hr.1, hr.2, hm2, hm', he, he', hv, mul_nonneg hc.le hv',
      mul_le_mul_of_nonneg_right hc' hv']

end BoundaryPacking

/-!
The floor tips and two samples of each supporting line suffice. Between
the samples the roof is exact. Between the two outermost samples a chord
bounds the roof from below. No enumeration of line intersections is needed.
-/

namespace BoundaryPacking

noncomputable def roofCenter (i : ℕ) : ℝ := 2 * (i : ℝ) - 1

structure HullData (m : ℕ) (L : ℝ) (a b : ℕ → ℝ) (V : Set (ℝ × ℝ)) : Prop where
  bounds : ∀ x y, (x,y) ∈ V →
    0 ≤ x ∧ x ≤ L ∧ 0 ≤ y ∧ y ≤ spacingHi m ∧ y ≤ x
  above : ∀ i, 1 ≤ i → i ≤ m → ∀ x y, (x,y) ∈ V → y ≤ a i * x + b i
  left : (0,0) ∈ V
  right : (L,0) ∈ V
  samples : ∀ i, 1 ≤ i → i ≤ m → ∀ x, |x - roofCenter i| = 1/4 →
    (x, a i * x + b i) ∈ V ∧ spacingLo m ≤ a i * x + b i

structure HullGeometry (m : ℕ) (L : ℝ) (a b : ℕ → ℝ) (B : Set (ℝ × ℝ)) : Prop where
  bounds : ∀ x y, (x,y) ∈ B →
    0 ≤ x ∧ x ≤ L ∧ 0 ≤ y ∧ y ≤ spacingHi m ∧ y ≤ x
  floor : ∀ x, 0 ≤ x → x ≤ L → (x,0) ∈ B
  roof : ∀ i, 1 ≤ i → i ≤ m → ∀ x, |x - roofCenter i| ≤ 1/4 →
    (x, a i * x + b i) ∈ B ∧ spacingLo m ≤ a i * x + b i
  low : ∀ x y, (x,y) ∈ B → 9/10 ≤ x → x ≤ L - 4/5 → y < spacingLo m → y = 0
  high : ∀ i, 1 ≤ i → i ≤ m → ∀ x y, (x,y) ∈ B →
    |x - roofCenter i| ≤ 1/4 → 0 < y → y = a i * x + b i

private theorem hull_bound {V : Set (ℝ × ℝ)} (u v w : ℝ)
    (h : ∀ x y, (x,y) ∈ V → u*x + v*y ≤ w) {x y : ℝ}
    (hp : (x,y) ∈ closure (convexHull ℝ V)) : u*x + v*y ≤ w := by
  let S : Set (ℝ × ℝ) := {p | u*p.1 + v*p.2 ≤ w}
  have hVS : V ⊆ S := fun p hp' => h p.1 p.2 hp'
  have hclosed : IsClosed S :=
    isClosed_le ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)) continuous_const
  have hconv : Convex ℝ S := by
    intro p hp' q hq s t hs ht he
    change u*p.1 + v*p.2 ≤ w at hp'
    change u*q.1 + v*q.2 ≤ w at hq
    change u*(s*p.1 + t*q.1) + v*(s*p.2 + t*q.2) ≤ w
    linarith only [mul_le_mul_of_nonneg_left hp' hs, mul_le_mul_of_nonneg_left hq ht,
      congrArg (fun r : ℝ => r*w) he]
  exact closure_minimal (convexHull_min hVS hconv) hclosed hp

/-- Interior points admit vertical motion in both directions. -/
private theorem hull_motion {C : Set (ℝ × ℝ)} {x y : ℝ} (h : (x,y) ∈ interior C) :
    ∃ u v, u < y ∧ y < v ∧ (x,u) ∈ C ∧ (x,v) ∈ C := by
  have ho : IsOpen {z : ℝ | (x,z) ∈ interior C} :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho y h
  have hmem (z : ℝ) (hz : |z-y| < ε) : (x,z) ∈ C := by
    have hz' : z ∈ Metric.ball y ε := by rwa [Metric.mem_ball, Real.dist_eq]
    exact interior_subset (hball hz')
  refine ⟨y - ε/2, y + ε/2, by linarith, by linarith, ?_, ?_⟩
  · apply hmem
    rw [abs_lt]
    constructor <;> linarith
  · apply hmem
    rw [abs_lt]
    constructor <;> linarith

private theorem hull_weights {l r x : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ s*l + t*r = x := by
  rcases (hl.trans hr).eq_or_lt with h | h
  · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by linarith⟩
  have hd := sub_pos.mpr h
  let t := (x-l)/(r-l)
  have ht : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  refine ⟨1-t, t, sub_nonneg.mpr ht, div_nonneg (sub_nonneg.mpr hl) hd.le,
    by linarith, ?_⟩
  have he : (r-l)*t = x-l := mul_div_cancel₀ _ hd.ne'
  linarith only [he]

private theorem hull_horizontal {C : Set (ℝ × ℝ)} (hc : Convex ℝ C)
    {l r x y : ℝ} (hl : (l,y) ∈ C) (hr : (r,y) ∈ C) (hlx : l ≤ x) (hxr : x ≤ r) :
    (x,y) ∈ C := by
  obtain ⟨s,t,hs,ht,he,hx⟩ := hull_weights hlx hxr
  have h := hc hl hr hs ht he
  change (s*l + t*r, s*y + t*y) ∈ C at h
  rwa [hx, ← add_mul, he, one_mul] at h

/-- The open triangle spanned by the floor and a point strictly above it
contains every point strictly between that point and its floor projection. -/
private theorem hull_triangle {C : Set (ℝ × ℝ)} {L x y Y : ℝ}
    (hc : Convex ℝ C) (hl : (0,0) ∈ C) (hr : (L,0) ∈ C) (htop : (x,Y) ∈ C)
    (hx : 0 < x) (hx' : x < L) (hy : 0 < y) (hy' : y < Y) :
    (x,y) ∈ interior C := by
  have hY := hy.trans hy'
  let f : ℝ × ℝ → ℝ := fun p => p.2 / Y
  have hf : Continuous f := continuous_snd.div_const Y
  let S : Set (ℝ × ℝ) := {p | 0 < f p ∧ f p < 1 ∧
    f p * x < p.1 ∧ p.1 < f p * x + (1 - f p)*L}
  have ho : IsOpen S :=
    (isOpen_lt continuous_const hf).inter ((isOpen_lt hf continuous_const).inter
      ((isOpen_lt (hf.mul continuous_const) continuous_fst).inter
        (isOpen_lt continuous_fst ((hf.mul continuous_const).add
          ((continuous_const.sub hf).mul continuous_const)))))
  have hsub : S ⊆ C := by
    rintro ⟨u,v⟩ ⟨h₁,h₂,h₃,h₄⟩
    let t := f (u,v)
    have he : t + (1-t) = 1 := by linarith
    have hv : t*Y = v := div_mul_cancel₀ _ hY.ne'
    have ha := hc htop hl h₁.le (sub_nonneg.mpr h₂.le) he
    have hb := hc htop hr h₁.le (sub_nonneg.mpr h₂.le) he
    change (t*x + (1-t)*0, t*Y + (1-t)*0) ∈ C at ha
    change (t*x + (1-t)*L, t*Y + (1-t)*0) ∈ C at hb
    simp only [hv, mul_zero, add_zero] at ha hb
    exact hull_horizontal hc ha hb h₃.le h₄.le
  have ht : f (x,y) < 1 := (div_lt_iff₀ hY).2 (by linarith)
  refine interior_maximal hsub ho ⟨div_pos hy hY, ht, ?_, ?_⟩
  · exact mul_lt_of_lt_one_left hx ht
  · change x < f (x,y)*x + (1 - f (x,y))*L
    linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hx')]

variable {m : ℕ} {L : ℝ} {a b : ℕ → ℝ} {V : Set (ℝ × ℝ)}

private theorem HullData.box (h : HullData m L a b V) (x y : ℝ)
    (hp : (x,y) ∈ closure (convexHull ℝ V)) :
    0 ≤ x ∧ x ≤ L ∧ 0 ≤ y ∧ y ≤ spacingHi m ∧ y ≤ x := by
  have hx := hull_bound (-1) 0 0 (V := V) (fun u v hu => by
    linarith only [(h.bounds u v hu).1]) hp
  have hx' := hull_bound 1 0 L (V := V) (fun u v hu => by
    linarith only [(h.bounds u v hu).2.1]) hp
  have hy := hull_bound 0 (-1) 0 (V := V) (fun u v hu => by
    linarith only [(h.bounds u v hu).2.2.1]) hp
  have hy' := hull_bound 0 1 (spacingHi m) (V := V) (fun u v hu => by
    linarith only [(h.bounds u v hu).2.2.2.1]) hp
  have he := hull_bound (-1) 1 0 (V := V) (fun u v hu => by
    linarith only [(h.bounds u v hu).2.2.2.2]) hp
  exact ⟨by linarith only [hx], by linarith only [hx'], by linarith only [hy],
    by linarith only [hy'], by linarith only [he]⟩

private theorem HullData.cap (h : HullData m L a b V) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ m)
    {x y : ℝ} (hp : (x,y) ∈ closure (convexHull ℝ V)) : y ≤ a i*x + b i := by
  have hb := hull_bound (-(a i)) 1 (b i) (V := V) (fun u v hu => by
    linarith only [h.above i hi hi' u v hu]) hp
  linarith only [hb]

private theorem HullData.line (h : HullData m L a b V) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ m)
    {x : ℝ} (hx : |x - roofCenter i| ≤ 1/4) :
    (x,a i*x + b i) ∈ convexHull ℝ V ∧ spacingLo m ≤ a i*x + b i := by
  let l := roofCenter i - 1/4
  let r := roofCenter i + 1/4
  obtain ⟨hl,hl'⟩ := h.samples i hi hi' l (by
    rw [abs_of_neg (show l - roofCenter i < 0 by unfold l; linarith)]
    unfold l
    linarith)
  obtain ⟨hr,hr'⟩ := h.samples i hi hi' r (by
    rw [abs_of_pos (show 0 < r - roofCenter i by unfold r; linarith)]
    unfold r
    linarith)
  obtain ⟨s,t,hs,ht,he,he'⟩ := hull_weights
    (show l ≤ x by unfold l; linarith only [(abs_le.mp hx).1])
    (show x ≤ r by unfold r; linarith only [(abs_le.mp hx).2])
  have hy : s*(a i*l+b i) + t*(a i*r+b i) = a i*x+b i := by
    linarith only [congrArg (fun z : ℝ => a i*z) he', congrArg (fun z : ℝ => z*b i) he]
  have hp := convex_convexHull ℝ V (subset_convexHull ℝ V hl) (subset_convexHull ℝ V hr)
    hs ht he
  change (s*l+t*r, s*(a i*l+b i) + t*(a i*r+b i)) ∈ convexHull ℝ V at hp
  rw [he', hy] at hp
  exact ⟨hp, by linarith only [hy, mul_le_mul_of_nonneg_left hl' hs,
    mul_le_mul_of_nonneg_left hr' ht, congrArg (fun z : ℝ => z*spacingLo m) he]⟩

private theorem HullData.chord (h : HullData m L a b V) (hm : 2 ≤ m)
    (hL : |L - (↑(2*m : ℕ) : ℝ)| ≤ 1/100) {x : ℝ} (hx : 9/10 ≤ x) (hx' : x ≤ L - 4/5) :
    ∃ Y, (x,Y) ∈ convexHull ℝ V ∧ spacingLo m ≤ Y := by
  let l := roofCenter 1 - 1/4
  let r := roofCenter m + 1/4
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  obtain ⟨hl,hl'⟩ := h.line (i := 1) le_rfl hm' (x := l) (by
    unfold l
    rw [abs_le]
    constructor <;> linarith)
  obtain ⟨hr,hr'⟩ := h.line (i := m) hm' le_rfl (x := r) (by
    unfold r
    rw [abs_le]
    constructor <;> linarith)
  have hxl : l ≤ x := by
    unfold l roofCenter
    rw [Nat.cast_one]
    linarith only [hx]
  have hxr : x ≤ r := by
    have hL' := (abs_le.mp hL).2
    rw [Nat.cast_mul, Nat.cast_ofNat] at hL'
    unfold r roofCenter
    linarith only [hL', hx']
  obtain ⟨s,t,hs,ht,he,he'⟩ := hull_weights hxl hxr
  have hp := convex_convexHull ℝ V hl hr hs ht he
  change (s*l+t*r, s*(a 1*l+b 1) + t*(a m*r+b m)) ∈ convexHull ℝ V at hp
  rw [he'] at hp
  refine ⟨_, hp, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hl' hs, mul_le_mul_of_nonneg_left hr' ht,
    congrArg (fun z : ℝ => z*spacingLo m) he]

private theorem hull_window {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ m)
    (hL : |L - (↑(2*m : ℕ) : ℝ)| ≤ 1/100) {x : ℝ} (hx : |x - roofCenter i| ≤ 1/4) :
    0 < x ∧ x < L := by
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi₂ : (i : ℝ) ≤ m := by exact_mod_cast hi'
  have hL' := (abs_le.mp hL).1
  rw [Nat.cast_mul, Nat.cast_ofNat] at hL'
  unfold roofCenter at hx
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  constructor <;> linarith only [hi₁, hi₂, hL', hx₁, hx₂]

/-- A certificate of supporting inequalities and sampled points yields all
the boundary facts needed for spacing, mobility, and the arithmetic chain. -/
theorem hull_geometry (hm : 2 ≤ m) (hL : |L - (↑(2*m : ℕ) : ℝ)| ≤ 1/100)
    (h : HullData m L a b V) :
    HullGeometry m L a b (frontier (convexHull ℝ V)) ∧
      (interior (convexHull ℝ V)).Nonempty := by
  have hc := convex_convexHull ℝ V
  have hl := subset_convexHull ℝ V h.left
  have hr := subset_convexHull ℝ V h.right
  refine ⟨⟨fun x y hp => h.box x y hp.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx hx'
    refine ⟨subset_closure (hull_horizontal hc hl hr hx hx'), ?_⟩
    intro hint
    obtain ⟨u,v,hu,_,hu',_⟩ := hull_motion hint
    exact hu.not_ge (h.box x u (subset_closure hu')).2.2.1
  · intro i hi hi' x hx
    obtain ⟨hp, hheight⟩ := h.line hi hi' hx
    refine ⟨⟨subset_closure hp, ?_⟩, hheight⟩
    intro hint
    obtain ⟨u,v,_,hv,_,hv'⟩ := hull_motion hint
    exact hv.not_ge (h.cap hi hi' (subset_closure hv'))
  · intro x y hp hx hx' hy
    have hy' := (h.box x y hp.1).2.2.1
    obtain ⟨Y,hY,hY'⟩ := h.chord hm hL hx hx'
    exact le_antisymm (le_of_not_gt fun hpos =>
      hp.2 (hull_triangle hc hl hr hY (by linarith only [hx]) (by linarith only [hx'])
        hpos (hy.trans_le hY'))) hy'
  · intro i hi hi' x y hp hx hy
    have hw := hull_window hi hi' hL hx
    exact le_antisymm (h.cap hi hi' hp.1) (le_of_not_gt fun hlt =>
      hp.2 (hull_triangle hc hl hr (h.line hi hi' hx).1 hw.1 hw.2 hy hlt))
  · have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
    have hx : |roofCenter 1 - roofCenter 1| ≤ 1/4 := by norm_num
    obtain ⟨hp,hp'⟩ := h.line le_rfl hm' hx
    obtain ⟨he,_,_,ht,_⟩ := spacing_parameters hm
    have hpos : 0 < spacingLo m := mul_pos he (by linarith only [ht])
    have hw := hull_window le_rfl hm' hL hx
    refine ⟨(roofCenter 1,spacingLo m/2), hull_triangle hc hl hr hp hw.1 hw.2 ?_ ?_⟩
    · linarith only [hpos]
    · linarith only [hpos, hp']

end BoundaryPacking

/-!
The rational vertex list consists of two floor tips and two samples in each
roof window. Casting the list into the real plane preserves their positions
and the supporting inequalities of the sampled roof.
-/

namespace BoundaryPacking

def vertexSet (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ q ∈ polygonQ m, p = ((q.1 : ℝ), (q.2 : ℝ))}

private theorem sample_cast (m i : ℕ) (t : ℚ) :
    (((sampleQ m i t).1 : ℝ), ((sampleQ m i t).2 : ℝ)) =
      (roofCenter i + (t : ℝ),
        (lineA m i : ℝ) * (roofCenter i + (t : ℝ)) + (lineB m i : ℝ)) := by
  simp [sampleQ, centerQ, roofCenter]

private theorem vertex_cases {m : ℕ} {x y : ℝ} (hp : (x,y) ∈ vertexSet m) :
    (x = 0 ∧ y = 0) ∨ (x = (lenQ m : ℝ) ∧ y = 0) ∨
      ∃ i, 1 ≤ i ∧ i ≤ m ∧ |x - roofCenter i| = 1/4 ∧
        y = (lineA m i : ℝ)*x + (lineB m i : ℝ) := by
  obtain ⟨q,hq,he⟩ := hp
  simp only [polygonQ, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | ⟨j,hj,hq⟩
  · left
    simpa using he
  · right
    left
    simpa using he
  · right
    right
    refine ⟨j+1, by omega, by omega, ?_⟩
    have aux (t : ℚ) (ht : |(t : ℝ)| = 1/4) (hq' : q = sampleQ m (j+1) t) :
        |x - roofCenter (j+1)| = 1/4 ∧
        y = (lineA m (j+1) : ℝ)*x + (lineB m (j+1) : ℝ) := by
      rw [hq', sample_cast] at he
      obtain ⟨hx,hy⟩ := Prod.mk.inj he
      rw [hx, add_sub_cancel_left]
      exact ⟨ht, hy⟩
    rcases hq with hq | hq
    · exact aux (-1/4) (by norm_num) hq
    · exact aux (1/4) (by norm_num) hq

private theorem sample_mem {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m)
    {x : ℝ} (hx : |x - roofCenter i| = 1/4) :
    (x, (lineA m i : ℝ)*x + (lineB m i : ℝ)) ∈ vertexSet m := by
  have h : ∃ t : ℚ, (t = -1/4 ∨ t = 1/4) ∧ x = roofCenter i + (t : ℝ) := by
    rcases le_total (x - roofCenter i) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at hx
      refine ⟨-1/4, .inl rfl, ?_⟩
      norm_num
      linarith only [hx]
    · rw [abs_of_nonneg hpos] at hx
      refine ⟨1/4, .inr rfl, ?_⟩
      norm_num
      linarith only [hx]
  obtain ⟨t,ht,he⟩ := h
  refine ⟨sampleQ m i t, ?_, ?_⟩
  · unfold polygonQ
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨i-1, List.mem_range.mpr (by omega), ?_⟩
    rw [show i-1+1 = i by omega]
    rcases ht with rfl | rfl <;> simp
  · rw [sample_cast, he]

/-- The real images of the encoded vertices certify the geometric hypotheses. -/
theorem polygon_data {m : ℕ} (hm : 2 ≤ m)
    (hL : |(lenQ m : ℝ) - ↑(2*m : ℕ)| ≤ 1/100)
    (ha : ∀ i, 1 ≤ i → i ≤ m →
      |(lineA m i : ℝ) + 2*roofC m*(2*(i : ℝ)-1)| < roofC m/(10*(m : ℝ)))
    (hb : ∀ i, 1 ≤ i → i ≤ m →
      |(lineB m i : ℝ) - (spacingEpsilon m + roofC m*(2*(i : ℝ)-1)^2)| <
        roofC m/(10*(m : ℝ))) :
    HullData m (lenQ m : ℝ) (fun i => lineA m i) (fun i => lineB m i) (vertexSet m) := by
  let a := fun i => (lineA m i : ℝ)
  let b := fun i => (lineB m i : ℝ)
  have hn : (1 : ℝ) ≤ ↑(2*m : ℕ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  have hL0 : 0 ≤ (lenQ m : ℝ) := by linarith only [hn, (abs_le.mp hL).1]
  obtain ⟨he,_,ht,ht',_⟩ := spacing_parameters hm
  have hlo : 0 ≤ spacingLo m := mul_nonneg he.le (by linarith only [ht'])
  have hhi : 0 ≤ spacingHi m := mul_nonneg he.le (by linarith only [ht])
  have bound (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ lenQ m) :
      spacingLo m ≤ a i*x+b i ∧ a i*x+b i ≤ spacingHi m :=
    roof_bounds (a := a) (b := b) hm hL ha hb hi him hx hx'
  have window (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) (x : ℝ)
      (hx : |x - roofCenter i| = 1/4) :
      0 ≤ x ∧ x ≤ (lenQ m : ℝ) ∧ spacingLo m ≤ a i*x+b i ∧
        a i*x+b i ≤ spacingHi m ∧ a i*x+b i ≤ x := by
    obtain ⟨hl,hr⟩ := roof_caps (x := x) hm hL hi him hx.le
    have hx0 := hhi.trans hl.le
    have hxL : x ≤ (lenQ m : ℝ) := by linarith only [hr, hhi]
    obtain ⟨hl',hr'⟩ := bound i hi him x hx0 hxL
    exact ⟨hx0, hxL, hl', hr', hr'.trans hl.le⟩
  constructor
  · intro x y hp
    rcases vertex_cases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,him,hx,rfl⟩
    · exact ⟨le_rfl,hL0,le_rfl,hhi,le_rfl⟩
    · exact ⟨hL0,le_rfl,le_rfl,hhi,hL0⟩
    · obtain ⟨hx0,hxL,hl,hu,hcap⟩ := window i hi him x hx
      exact ⟨hx0,hxL,hlo.trans hl,hu,hcap⟩
  · intro i hi him x y hp
    rcases vertex_cases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨j,hj,hjm,hx,rfl⟩
    · exact hlo.trans (bound i hi him 0 le_rfl hL0).1
    · exact hlo.trans (bound i hi him _ hL0 le_rfl).1
    · by_cases heq : j = i
      · subst j
        exact le_rfl
      · exact (roof_strict (a := a) (b := b) (x := x) hm ha hb hj hjm hi him heq hx.le).le
  · exact ⟨(0,0), by simp [polygonQ], by simp⟩
  · exact ⟨(lenQ m,0), by simp [polygonQ], by simp⟩
  · intro i hi him x hx
    exact ⟨sample_mem hi him hx, (window i hi him x hx).2.2.1⟩

end BoundaryPacking

namespace BoundaryPacking

theorem sort_columns {N : ℕ} {P : Fin (N+1) → ℝ × ℝ} {B : Set (ℝ × ℝ)} {s : ℝ}
    (hb : ∀ i, P i ∈ B)
    (hd : ∀ i j, i ≠ j → s ≤ ((P i).1 - (P j).1)^2 + ((P i).2 - (P j).2)^2) :
    ∃ x y : ℕ → ℝ, (∀ j, j ≤ N → (x j,y j) ∈ B) ∧
      (∀ i, i < N → x i ≤ x (i+1)) ∧
      (∀ i, i < N → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2) ∧
      (∀ i, i ≤ N → ∃ k, x i = (P k).1) := by
  let f := fun i => (P i).1
  let e := Tuple.sort f
  let k := fun i : ℕ => (⟨min i N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N+1))
  have hk (i : ℕ) (hi : i < N) : k i < k (i+1) := by
    change min i N < min (i+1) N
    rw [min_eq_left hi.le,min_eq_left hi]
    exact Nat.lt_succ_self _
  refine ⟨fun i => (P (e (k i))).1, fun i => (P (e (k i))).2, ?_, ?_, ?_, ?_⟩
  · exact fun i _ => hb (e (k i))
  · exact fun i hi => Tuple.monotone_sort f (hk i hi).le
  · exact fun i hi => hd _ _ (e.injective.ne (hk i hi).ne')
  · exact fun i _ => ⟨e (k i),rfl⟩

end BoundaryPacking

/-!
An equally spaced grid alternates between the floor and the sampled roof.
Adjacent columns gain the full lower height in vertical separation. Columns
at least two steps apart already have enough horizontal separation.
-/

namespace BoundaryPacking

private theorem trial_column {N j : ℕ} {d L : ℝ}
    (hL : |L - (N : ℝ)| ≤ 1/100) (hd : (N : ℝ)*d = L) (hj : j ≤ N) :
    |(j : ℝ)*d - j| ≤ 1/4 := by
  have he (k : ℕ) : |(k : ℝ)*d - k| = (k : ℝ)*|d-1| := by
    rw [show (k : ℝ)*d - k = (k : ℝ)*(d-1) by rw [mul_sub, mul_one],
      abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  rw [he]
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
  refine (mul_le_mul_of_nonneg_right hj' (abs_nonneg (d-1))).trans ?_
  rw [← he, hd]
  linarith only [hL]

private theorem trial_pairs {N : ℕ} {d H : ℝ} {y : ℕ → ℝ}
    (hH : 0 ≤ H) (hd : H ≤ d)
    (hy : ∀ j, j ≤ N → (j % 2 = 0 → y j = 0) ∧ (j % 2 = 1 → H ≤ y j)) :
    ∀ i j, i ≤ N → j ≤ N → i ≠ j →
      d^2 + H^2 ≤ ((j : ℝ)*d - (i : ℝ)*d)^2 + (y j - y i)^2 := by
  have hd' := hH.trans hd
  have forward (i j : ℕ) (hij : i < j) (hj : j ≤ N) :
      d^2 + H^2 ≤ ((j : ℝ)*d - (i : ℝ)*d)^2 + (y j - y i)^2 := by
    by_cases hadj : j = i+1
    · subst j
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
      apply add_le_add le_rfl
      by_cases hi : i % 2 = 0
      · have he := (hy i (by omega)).1 hi
        have ho := (hy (i+1) hj).2 (by omega)
        apply sq_le_sq' <;> linarith only [he, ho, hH]
      · have ho := (hy i (by omega)).2 (by omega)
        have he := (hy (i+1) hj).1 (by omega)
        have hs : H^2 ≤ (y i - y (i+1))^2 := by
          apply sq_le_sq' <;> linarith only [he, ho, hH]
        linarith only [hs]
    · have hij' : (i : ℝ) + 2 ≤ j := by
        exact_mod_cast (show i+2 ≤ j by omega)
      have hg : (2*d)^2 ≤ ((j : ℝ)*d - (i : ℝ)*d)^2 := by
        apply sq_le_sq' <;> linarith only [mul_le_mul_of_nonneg_right hij' hd', hd']
      linarith only [hg, (sq_le_sq₀ hH hd').2 hd, sq_nonneg d, sq_nonneg (y j - y i)]
  intro i j hi hj hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact forward i j hij hj
  · linarith only [forward j i hji hi]

/-- The alternating grid attains the separation used in the spacing argument. -/
theorem trial {m : ℕ} {L : ℝ} {a b : ℕ → ℝ} {B : Set (ℝ × ℝ)}
    (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100) (h : HullGeometry m L a b B) :
    ∃ x y : ℕ → ℝ, (∀ j, j ≤ 2*m → (x j,y j) ∈ B) ∧
      ∀ i j, i ≤ 2*m → j ≤ 2*m → i ≠ j →
        (L / ↑(2*m : ℕ))^2 + spacingLo m ^ 2 ≤ (x j - x i)^2 + (y j - y i)^2 := by
  let d := L / ↑(2*m : ℕ)
  have hn : (1 : ℝ) ≤ ↑(2*m : ℕ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  have hn' : (0 : ℝ) < ↑(2*m : ℕ) := by linarith only [hn]
  have hd : (↑(2*m : ℕ) : ℝ)*d = L := mul_div_cancel₀ _ hn'.ne'
  have hd' : 99/100 ≤ d := by
    apply (le_div_iff₀ hn').2
    linarith only [hn, (abs_le.mp hL).1]
  obtain ⟨he,he',ht,ht',_⟩ := spacing_parameters hm
  have hlo : 0 ≤ spacingLo m := mul_nonneg he.le (by linarith only [ht'])
  have hld : spacingLo m ≤ d := by
    unfold spacingLo
    linarith only [hd', he', mul_nonneg he.le ht.le]
  let x := fun j : ℕ => (j : ℝ)*d
  let y := fun j : ℕ => if j % 2 = 0 then 0 else
    a ((j+1)/2) * x j + b ((j+1)/2)
  have hc (j : ℕ) (hj : j ≤ 2*m) :
      (x j,y j) ∈ B ∧ (j % 2 = 0 → y j = 0) ∧ (j % 2 = 1 → spacingLo m ≤ y j) := by
    by_cases hpar : j % 2 = 0
    · have hj' : (j : ℝ) ≤ ↑(2*m : ℕ) := by exact_mod_cast hj
      have hx : 0 ≤ x j := mul_nonneg (Nat.cast_nonneg j) (hlo.trans hld)
      have hx' : x j ≤ L := (mul_le_mul_of_nonneg_right hj' (hlo.trans hld)).trans_eq hd
      have hy : y j = 0 := if_pos hpar
      rw [hy]
      exact ⟨h.floor _ hx hx', fun _ => rfl, fun hodd => by omega⟩
    · have hj' : 2 * (↑((j+1)/2 : ℕ) : ℝ) = (j : ℝ) + 1 := by
        exact_mod_cast (show 2*((j+1)/2) = j+1 by omega)
      have heq : roofCenter ((j+1)/2) = j := by
        unfold roofCenter
        linarith only [hj']
      have hw : |x j - roofCenter ((j+1)/2)| ≤ 1/4 := by
        rw [heq]
        exact trial_column hL hd hj
      have hr := h.roof ((j+1)/2) (by omega) (by omega) (x j) hw
      have hy : y j = a ((j+1)/2) * x j + b ((j+1)/2) := if_neg hpar
      rw [hy]
      exact ⟨hr.1, fun hzero => (hpar hzero).elim, fun _ => hr.2⟩
  exact ⟨x,y,fun j hj => (hc j hj).1,
    trial_pairs (N := 2*m) (y := y) hlo hld (fun j hj => (hc j hj).2)⟩

end BoundaryPacking

/-!
When one consecutive edge has slack, shift the whole prefix right and
the suffix left. The shift grows linearly with the index distance from
the corresponding fixed endpoint. Each other gap gains one step. The
strip is thin enough that the possible vertical losses are smaller.
-/

namespace BoundaryPacking

/-- T bounds all individual displacements, and τ is the increase in each
gap except the distinguished one of length g and squared slack q. -/
private theorem perturb_size {n ρ g q : ℝ} (hn : 1 ≤ n)
    (hρ : 0 < ρ) (hg : 0 ≤ g) (hq : 0 < q) :
    ∃ τ T : ℝ, 0 < τ ∧ n*τ = T ∧ τ ≤ T ∧ T < ρ ∧ T ≤ 1/100 ∧
      10*(g+1)*T ≤ q := by
  have hn' : 0 < n := by linarith only [hn]
  have hg' : 0 < 10*(g+1) := by linarith only [hg]
  let T : ℝ := min (ρ/2) (min (1/100) (q / (10*(g+1))))
  have hT : 0 < T := lt_min (by linarith only [hρ])
    (lt_min (by norm_num) (div_pos hq hg'))
  have hTρ : T ≤ ρ/2 := min_le_left _ _
  have hT' : T ≤ min (1/100) (q / (10*(g+1))) := min_le_right _ _
  refine ⟨T/n, T, div_pos hT hn', mul_div_cancel₀ _ hn'.ne', ?_,
    by linarith only [hTρ, hρ], hT'.trans (min_le_left _ _), ?_⟩
  · apply (div_le_iff₀ hn').2
    linarith only [mul_le_mul_of_nonneg_left hn hT.le]
  · rw [mul_comm]
    exact (le_div_iff₀ hg').mp (hT'.trans (min_le_right _ _))

private theorem perturb_offsets {N k : ℕ} {τ T : ℝ}
    (hk : k < N) (hτ : 0 < τ) (ht : (N : ℝ)*τ = T) :
    ∃ u : ℕ → ℝ, u 0 = 0 ∧ u N = 0 ∧ (∀ j, j ≤ N → |u j| ≤ T) ∧
      ∀ i, i < N → i ≠ k → u (i+1) - u i = τ := by
  let u := fun j : ℕ => (if j ≤ k then (j : ℝ) else (j : ℝ) - (N : ℝ)) * τ
  refine ⟨u, by simp [u], by simp [u, not_le.mpr hk], ?_, ?_⟩
  · intro j hj
    have h1 := mul_nonneg (show 0 ≤ (j : ℝ) from Nat.cast_nonneg j) hτ.le
    have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ (N : ℝ) by exact_mod_cast hj) hτ.le
    unfold u
    split <;> apply abs_le.mpr <;> constructor <;> linarith only [h1, h2, ht]
  · intro i _ hi
    unfold u
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [if_pos (show i+1 ≤ k by omega), if_pos hi.le, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [if_neg (show ¬i+1 ≤ k by omega), if_neg (not_le.mpr hi), Nat.cast_add, Nat.cast_one]
      linarith

/-- The height tolerance is small enough even with the factor N from
the largest displacement and the factor four from varying both ends. -/
private theorem perturb_height {m : ℕ} {τ T : ℝ}
    (hm : 2 ≤ m) (hτ : 0 < τ) (ht : (↑(2*m : ℕ) : ℝ)*τ = T) :
    4 * spacingHi m * T ≤ τ / 10 := by
  obtain ⟨he, _, _, ht', _⟩ := spacing_parameters hm
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have heq : (↑(2*m : ℕ) : ℝ) * spacingEpsilon m = 1/50 := by
    unfold spacingEpsilon
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc]
    apply (div_eq_iff (by linarith only [hm'] : 100 * (m : ℝ) ≠ 0)).2
    linarith
  have hs : spacingHi m ≤ 101/100 * spacingEpsilon m := by
    unfold spacingHi
    linarith only [mul_le_mul_of_nonneg_left ht' he.le]
  have h : 4 * spacingHi m * (↑(2*m : ℕ) : ℝ) ≤ 1/10 := by
    linarith only [heq, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (2*m))]
  rw [← ht]
  linarith only [mul_le_mul_of_nonneg_right h hτ.le]

/-- Only the original heights need bounding. Use the tangent inequality
for the square of the new vertical difference. -/
private theorem perturb_vertical {a b a' b' H τ T : ℝ}
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H)
    (ha' : |a'-a| ≤ T) (hb' : |b'-b| ≤ T) (hH : 4*H*T ≤ τ/10) :
    (a-b)^2 - τ/10 ≤ (a'-b')^2 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha'
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb'
  have h1 : 0 ≤ H + (a-b) := by linarith only [ha.1, hb.2]
  have h2 : 0 ≤ H - (a-b) := by linarith only [ha.2, hb.1]
  have h3 : 0 ≤ 2*T + (a'-b'-(a-b)) := by linarith only [ha₁, hb₂]
  have h4 : 0 ≤ 2*T - (a'-b'-(a-b)) := by linarith only [ha₂, hb₁]
  linarith only [hH, mul_nonneg h1 h3, mul_nonneg h2 h4, sq_nonneg (a'-b'-(a-b))]

private theorem perturb_pairs {N : ℕ} {x y : ℕ → ℝ} {s : ℝ}
    (hg : ∀ i, i < N → 22/25 ≤ x (i+1) - x i)
    (hd : ∀ i, i < N → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2)
    (hs : s ≤ 301/100) :
    ∀ i j, i ≤ N → j ≤ N → i ≠ j → s ≤ (x j - x i)^2 + (y j - y i)^2 := by
  have hmono : ∀ i j, i ≤ j → j ≤ N → x i ≤ x j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => linarith only [ih (by omega), hg j (by omega)]
  have hforward : ∀ i j, i < j → j ≤ N → s ≤ (x j - x i)^2 + (y j - y i)^2 := by
    intro i j hij hj
    by_cases h : j = i+1
    · subst j
      exact hd i hj
    have hgap : 44/25 ≤ x j - x i := by
      linarith only [hg i (by omega), hg (i+1) (by omega), hmono (i+2) j (by omega) hj]
    have hp : 0 ≤ x j - x i + 44/25 := by linarith only [hgap]
    linarith only [mul_nonneg (sub_nonneg.mpr hgap) hp, sq_nonneg (y j - y i), hs]
  intro i j hi hj hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hforward i j h hj
  · linarith only [hforward j i h hi]

private theorem perturb_move {N : ℕ} {x y u : ℕ → ℝ} {B : Set (ℝ × ℝ)} {ρ T : ℝ}
    (hleft : (x 0, y 0) ∈ B) (hright : (x N, y N) ∈ B)
    (hlocal : ∀ j, 0 < j → j < N → ∀ dx : ℝ, |dx| < ρ →
      ∃ b : ℝ, (x j + dx, b) ∈ B ∧ |b - y j| ≤ |dx|)
    (h0 : u 0 = 0) (hN : u N = 0) (hu : ∀ j, j ≤ N → |u j| ≤ T)
    (hT : T < ρ) :
    ∃ y' : ℕ → ℝ, ∀ j, j ≤ N → (x j + u j, y' j) ∈ B ∧ |y' j - y j| ≤ T := by
  have h : ∀ j, ∃ b : ℝ, j ≤ N → (x j + u j, b) ∈ B ∧ |b - y j| ≤ T := by
    intro j
    by_cases hj : j ≤ N
    · have hbound := hu j hj
      by_cases hj0 : j = 0
      · subst j
        refine ⟨y 0, fun _ => ⟨?_, ?_⟩⟩
        · simpa [h0] using hleft
        · simpa [h0] using hbound
      by_cases hjN : j = N
      · subst j
        refine ⟨y N, fun _ => ⟨?_, ?_⟩⟩
        · simpa [hN] using hright
        · simpa [hN] using hbound
      obtain ⟨b,hb,hb'⟩ := hlocal j (by omega) (by omega) (u j) (hbound.trans_lt hT)
      exact ⟨b, fun _ => ⟨hb, hb'.trans hbound⟩⟩
    · exact ⟨y j, fun h' => (hj h').elim⟩
  exact ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩

private theorem perturb_edge {g g' v v' s τ T : ℝ}
    (hτ : 0 < τ) (hT : τ ≤ T)
    (hg : 9/10 ≤ g) (hg' : g - 2*T ≤ g')
    (hv : v^2 - τ/10 ≤ v'^2) (hd : s ≤ g^2 + v^2)
    (hcase : g' = g + τ ∨ 10*(g+1)*T ≤ g^2 + v^2 - s) :
    s + τ ≤ g'^2 + v'^2 := by
  rcases hcase with h | h
  · rw [h]
    linarith only [mul_le_mul_of_nonneg_right hg hτ.le, sq_nonneg τ, hτ, hv, hd]
  · have hg0 : 0 ≤ g := by linarith only [hg]
    have hT0 : 0 ≤ T := hτ.le.trans hT
    linarith only [mul_le_mul_of_nonneg_left hg' hg0, sq_nonneg (g'-g),
      mul_nonneg hg0 hT0, h, hv, hτ, hT]

/-- A single strict adjacent inequality lets us improve the common lower
bound for all pairs. Only interior points require a mobility hypothesis.
The two tips themselves may be corners. -/
theorem spacing_perturb {m : ℕ} {x y : ℕ → ℝ} {s : ℝ} {B : Set (ℝ × ℝ)}
    (hm : 2 ≤ m) (hs : s < 3)
    (hg : ∀ i, i < 2*m → 9/10 ≤ x (i+1) - x i)
    (hy : ∀ i, i ≤ 2*m → 0 ≤ y i ∧ y i ≤ spacingHi m)
    (hdist : ∀ i, i < 2*m → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2)
    (hslack : ∃ i, i < 2*m ∧ s < (x (i+1) - x i)^2 + (y (i+1) - y i)^2)
    (hleft : (x 0, y 0) ∈ B) (hright : (x (2*m), y (2*m)) ∈ B)
    (hlocal : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, 0 < j → j < 2*m → ∀ dx : ℝ, |dx| < ρ →
      ∃ b : ℝ, (x j + dx, b) ∈ B ∧ |b - y j| ≤ |dx|) :
    ∃ (x' y' : ℕ → ℝ) (s' : ℝ), s < s' ∧ (∀ j, j ≤ 2*m → (x' j,y' j) ∈ B) ∧
      ∀ i j, i ≤ 2*m → j ≤ 2*m → i ≠ j → s' ≤ (x' j - x' i)^2 + (y' j - y' i)^2 := by
  obtain ⟨k, hk, hq⟩ := hslack
  obtain ⟨ρ, hρ, hmove⟩ := hlocal
  have hn : (1 : ℝ) ≤ ↑(2*m : ℕ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  have hk' : 0 ≤ x (k+1) - x k := by linarith only [hg k hk]
  obtain ⟨τ, T, hτ, ht, hτT, hTρ, hT, hq'⟩ := perturb_size hn hρ hk' (sub_pos.mpr hq)
  obtain ⟨u, h0, hN, hu, hu'⟩ := perturb_offsets hk hτ ht
  obtain ⟨y', hy'⟩ := perturb_move hleft hright hmove h0 hN hu hTρ
  let x' := fun j => x j + u j
  have hdisp : ∀ i, i < 2*m → x (i+1) - x i - 2*T ≤ x' (i+1) - x' i := by
    intro i hi
    unfold x'
    linarith only [(abs_le.mp (hu (i+1) hi)).1, (abs_le.mp (hu i hi.le)).2]
  refine ⟨x', y', s + τ, by linarith only [hτ], fun j hj => (hy' j hj).1, ?_⟩
  apply perturb_pairs
  · intro i hi
    linarith only [hg i hi, hdisp i hi, hT]
  · intro i hi
    have hv := perturb_vertical (hy (i+1) hi) (hy i hi.le)
      (hy' (i+1) hi).2 (hy' i hi.le).2 (perturb_height hm hτ ht)
    apply perturb_edge hτ hτT (hg i hi) (hdisp i hi) hv (hdist i hi)
    by_cases h : i = k
    · subst i
      exact .inr hq'
    · left
      unfold x'
      linarith only [hu' i hi h]
  · linarith only [hs, hτT, hT]

end BoundaryPacking

namespace BoundaryPacking
open Finset
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem two_unit (w : Valuation ℝ Γ) (h5 : w 5 < 1) : w 2 = 1 := by
  apply (sq_eq_sq₀ zero_le zero_le).mp
  have hf : w 5 < w 1 := by rwa [w.map_one]
  rw [← w.map_pow,show (2:ℝ)^2 = 5 - 1 by norm_num,
      w.map_sub_eq_of_lt_right hf,w.map_one,one_pow]

theorem thirty_five (w : Valuation ℝ Γ) (h5 : w 5 < 1) : w 35 = w 5 := by
  have h : w 5 < w 2 := by rwa [two_unit w h5]
  rw [show (35:ℝ) = 5 * (5+2) by norm_num, w.map_mul,
      w.map_add_eq_of_lt_right h,two_unit w h5,mul_one]

noncomputable def residue (x y : ℝ) : ℝ := y^2 + 2*x + x^2 - 35

/-- The terminal index corresponds to the first unknown floor point.
Index zero corresponds to the known right tip. -/
def NearChain (w : Valuation ℝ Γ) (u : ℕ → ℝ) (n : ℕ) : Prop :=
  u 0 = 0 ∧ ∀ M : Γ, 1 ≤ M → (∀ j ≤ n, w (u j) ≤ M) →
   ∀ i < n, w (residue (u i) (u (i+1))) ≤ w 5 ^ 2 * M^2

private theorem step_lt (w : Valuation ℝ Γ) (h5 : w 5 < 1) {M : Γ} (hm : 1 < M)
    {x y : ℝ} (hx : w x < M) (h : w (residue x y) ≤ w 5 ^ 2 * M^2) :
    w y < M := by
  have h₁ : 1 < M^2 := one_lt_pow₀ hm (by decide)
  have h₂ : M ≤ M^2 := by
    rw [sq]
    exact le_mul_of_one_le_right zero_le hm.le
  have small : w 5 ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ h5 zero_le (n:=2) (by decide)
  have small' : w (residue x y) < M^2 :=
    h.trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans h₁) small)
  apply lt_of_pow_lt_pow_left₀ 2 zero_le
  rw [← w.map_pow, show y^2 = residue x y + 35 - 2*x - x^2 by unfold residue; ring]
  apply w.map_sub_lt
  · apply w.map_sub_lt
    · exact w.map_add_lt small' (by rw [thirty_five w h5]; exact h5.trans h₁)
    · rw [w.map_mul,two_unit w h5,one_mul]
      exact hx.trans_le h₂
  · rw [w.map_pow]
    exact pow_lt_pow_left₀ hx zero_le (by decide)

theorem chain_bounded (w : Valuation ℝ Γ) (h5 : w 5 < 1) {u : ℕ → ℝ} {n : ℕ}
    (h : NearChain w u n) : ∀ j ≤ n, w (u j) ≤ 1 := by
  let s := range (n+1)
  obtain ⟨k,hk,hmax⟩ := exists_max_image s (fun j => w (u j)) (by
    exact ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)
  have hub (j : ℕ) (hj : j ≤ n) : w (u j) ≤ w (u k) :=
    hmax _ (mem_range.mpr (Nat.lt_succ_of_le hj))
  suffices hh : w (u k) ≤ 1 from fun j hj => (hub j hj).trans hh
  apply le_of_not_gt
  intro large
  have go (i : ℕ) (hi : i ≤ n) : w (u i) < w (u k) := by
    induction i with
    | zero =>
      rw [h.1,w.map_zero]
      exact zero_lt_one.trans large
    | succ i ih => exact step_lt w h5 large (ih (by omega)) (h.2 _ large.le hub i hi)
  exact (lt_irrefl _) (go k (Nat.le_of_lt_succ (mem_range.mp hk)))

private theorem half_step (w : Valuation ℝ Γ) (h5 : w 5 < 1) {x y : ℝ}
    (hr : w (residue x y) ≤ w 5 ^ 2)
    (hx : x = 0 ∨ (w 5 < w x ∧ w x < 1)) :
    w y ^ 2 = max (w 5) (w x) ∧ w 5 < w y ∧ w y < 1 := by
  have pos5 : 0 < w 5 := zero_lt_iff.mpr (w.ne_zero_iff.mpr (by norm_num))
  have h₀ : w (y^2 + 2*x + x^2) = w 5 := by
    have hs : w (residue x y) < w 35 := by
      rw [thirty_five w h5]
      exact hr.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right pos5 h5)
    rw [← thirty_five w h5]
    exact w.map_eq_of_sub_lt hs
  have eq : w y ^ 2 = max (w 5) (w x) := by
    rw [← w.map_pow]
    rcases hx with rfl | ⟨a,b⟩
    · simpa [w.map_zero, max_eq_left pos5.le] using h₀
    have h₁ : w (2*x+x^2) = w x := by
      have h₂ : w (2*x) = w x := by rw [w.map_mul,two_unit w h5,one_mul]
      rw [w.map_add_eq_of_lt_left, h₂]
      rw [h₂,w.map_pow,sq]
      exact mul_lt_of_lt_one_right (pos5.trans a) b
    have hg : w (y^2+2*x+x^2) < w (2*x+x^2) := by rwa [h₀,h₁]
    have ht := w.map_sub_eq_of_lt_right hg
    rw [show y^2+2*x+x^2-(2*x+x^2)=y^2 by ring,h₁] at ht
    rwa [max_eq_right a.le]
  have ht : max (w 5) (w x) < 1 := by
    refine max_lt h5 ?_
    rcases hx with rfl|h'
    · rw [w.map_zero]
      exact zero_lt_one
    exact h'.2
  have uy : w y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [eq,one_pow]; exact ht)
  have pos : 0 < w y := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [eq,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact pos5.trans_le (le_max_left _ _)
  have uy' : w y ^ 2 < w y := by rw [sq]; exact mul_lt_of_lt_one_right pos uy
  exact ⟨eq, (le_max_left _ _).trans_lt (eq ▸ uy' : max (w 5) (w x) < w y), uy⟩

theorem chain_power (w : Valuation ℝ Γ) (h5 : w 5 < 1) {u : ℕ → ℝ} {n : ℕ}
    (hn : 0 < n) (h : NearChain w u n) : w (u n) ^ (2 ^ n : ℕ) = w 5 := by
  have hr (i : ℕ) (hi : i < n) : w (residue (u i) (u (i+1))) ≤ w 5 ^ 2 := by
    simpa using h.2 1 le_rfl (chain_bounded w h5 h) i hi
  have go (i : ℕ) (hi : i + 1 ≤ n) :
      w (u (i+1)) ^ (2 ^ (i+1) : ℕ) = w 5 ∧ w 5 < w (u (i+1)) ∧ w (u (i+1)) < 1 := by
    induction i with
    | zero =>
      obtain ⟨eq,hh⟩ := half_step w h5 (hr 0 hi) (Or.inl h.1)
      rw [h.1,w.map_zero,max_eq_left zero_le] at eq
      exact ⟨by simpa using eq,hh⟩
    | succ i ih =>
      obtain ⟨eq,hh⟩ := ih (by omega)
      obtain ⟨eq',hh'⟩ := half_step w h5 (hr (i+1) hi) (Or.inr hh)
      rw [max_eq_right hh.1.le] at eq'
      refine ⟨?_,hh'⟩
      rw [pow_succ 2 (i+1), Nat.mul_comm, pow_mul,eq']
      exact eq
  exact (Nat.sub_add_cancel hn ▸ (go (n-1) (by omega)).1 :
    w (u n) ^ (2 ^ n : ℕ) = w 5)

end BoundaryPacking

namespace BoundaryPacking

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

private theorem chain_nat_le (w : Valuation ℝ Γ) (n : ℕ) : w (n : ℝ) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, w.map_zero]; exact zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact w.map_add_le ih w.map_one.le

private theorem chain_mul_le (w : Valuation ℝ Γ) {x y : ℝ} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [w.map_mul]
  exact mul_le_mul_of_nonneg hx hy zero_le zero_le

private theorem chain_square_le (w : Valuation ℝ Γ) {q M : Γ} (hq : q ≤ 1)
    {v d : ℝ} (hv : w v ≤ M) (hd : w d ≤ q * M) :
    w ((v + d) ^ 2 - v ^ 2) ≤ q * M ^ 2 := by
  have hd' : w d ≤ M := hd.trans (mul_le_of_le_one_left zero_le hq)
  rw [show (v + d) ^ 2 - v ^ 2 = d * (v + (v + d)) by ring, sq M, ← mul_assoc]
  exact chain_mul_le w hd (w.map_add_le hv (w.map_add_le hv hd'))

/-- After clearing the denominator of the first center, the unperturbed
    quadratic contributes exactly 5⁴ times twice the square of the shift. -/
theorem first_chain_bound (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {M : Γ} (hm : 1 ≤ M) {u z a b : ℝ} (hu : w u ≤ M) (hz : z = u - 42 / 5)
    (ha : w (a - 7) ≤ w 5 ^ 5) (hb : w (b - 30) ≤ w 5 ^ 4) :
    w (z ^ 2 + (a * z + 2 * b) ^ 2 - 72) ≤ w 5 ^ 2 * M ^ 2 := by
  have h42 : w 42 ≤ 1 := by simpa only [Nat.cast_ofNat] using chain_nat_le w 42
  have h7 : w 7 ≤ 1 := by simpa only [Nat.cast_ofNat] using chain_nat_le w 7
  have h300 : w 300 ≤ 1 := by simpa only [Nat.cast_ofNat] using chain_nat_le w 300
  have h10 : w 10 ≤ 1 := by simpa only [Nat.cast_ofNat] using chain_nat_le w 10
  have hs : w (5 * z) ≤ M := by
    rw [show 5 * z = 5 * u - 42 by rw [hz]; ring]
    exact w.map_sub_le ((chain_mul_le w h5.le hu).trans (one_mul M).le) (h42.trans hm)
  let v := 7 * (5 * z) + 300
  let d := (a - 7) * (5 * z) + (b - 30) * 10
  have hv : w v ≤ M :=
    w.map_add_le ((chain_mul_le w h7 hs).trans (one_mul M).le) (h300.trans hm)
  have hd : w d ≤ w 5 ^ 4 * M := by
    have ha' : w (a - 7) ≤ w 5 ^ 4 :=
      ha.trans (pow_le_pow_of_le_one zero_le h5.le (by decide : 4 ≤ (5 : ℕ)))
    exact w.map_add_le (chain_mul_le w ha' hs) (chain_mul_le w hb (h10.trans hm))
  have he : (5 : ℝ) ^ 2 * (z ^ 2 + (a * z + 2 * b) ^ 2 - 72) =
      ((v + d) ^ 2 - v ^ 2) + 5 ^ 4 * (u * u + u * u) := by
    dsimp only [v, d]
    rw [hz]
    ring
  have hpos : 0 < w 5 := zero_lt_iff.mpr (w.ne_zero_iff.mpr (by simp))
  apply (mul_le_mul_iff_right₀ (pow_pos hpos 2)).mp
  rw [← w.map_pow, ← w.map_mul, he]
  have huu : w (u * u) ≤ M ^ 2 := by rw [sq]; exact chain_mul_le w hu hu
  have hp : w ((5 : ℝ) ^ 4) ≤ w 5 ^ 4 := (w.map_pow 5 4).le
  have hbound := w.map_add_le (chain_square_le w (pow_le_one₀ zero_le h5.le) hv hd)
    (chain_mul_le w hp (w.map_add_le huu huu))
  simpa only [w.map_pow, ← mul_assoc, ← pow_add, Nat.reduceAdd] using hbound

/-- The congruences on the two affine terms control the error for each
    subsequent link, including the last one with the prescribed endpoint. -/
theorem next_chain_bound (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {M : Γ} (hm : 1 ≤ M) {x y D E a : ℝ} (hx : w x ≤ M) (hy : w y ≤ M)
    (hD : w (D - 1) ≤ w 5 ^ 2) (hE : w (E - 1) ≤ w 5 ^ 2)
    (ha : w (a - 1) ≤ w 5 ^ 2) :
    w ((D + x - y) ^ 2 + (E + a * (x + y)) ^ 2 -
      (2 + 4 * x + 2 * x ^ 2 + 2 * y ^ 2)) ≤ w 5 ^ 2 * M ^ 2 := by
  have h1 : w 1 ≤ M := w.map_one.le.trans hm
  have hq : w 5 ^ 2 ≤ 1 := pow_le_one₀ zero_le h5.le
  have hM : w 5 ^ 2 ≤ w 5 ^ 2 * M := le_mul_of_one_le_right zero_le hm
  have hxy := w.map_add_le hx hy
  have hleft := chain_square_le w hq (w.map_sub_le (w.map_add_le h1 hx) hy) (hD.trans hM)
  have hright := chain_square_le w hq (w.map_add_le h1 hxy)
    (w.map_add_le (hE.trans hM) (chain_mul_le w ha hxy))
  rw [show (D + x - y) ^ 2 + (E + a * (x + y)) ^ 2 -
      (2 + 4 * x + 2 * x ^ 2 + 2 * y ^ 2) =
      ((1 + x - y + (D - 1)) ^ 2 - (1 + x - y) ^ 2) +
      ((1 + (x + y) + ((E - 1) + (a - 1) * (x + y))) ^ 2 - (1 + (x + y)) ^ 2) by ring]
  exact w.map_add_le hleft hright

end BoundaryPacking

namespace BoundaryPacking

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

private theorem nat_valuation_le_one (w : Valuation ℝ Γ) (n : ℕ) : w (n : ℝ) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, w.map_zero]; exact zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact w.map_add_le ih w.map_one.le

private theorem nat_valuation_power (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    (n : ℕ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : ℝ) = w 5 ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 5 (by decide)
  have hcop : Nat.Coprime m 5 :=
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hm).symm
  obtain ⟨b, _, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by decide)
  have hprod : (m : ℝ) * (b : ℝ) = 1 + 5 * (↑(m * b / 5 : ℕ) : ℝ) := by
    have h := (Nat.mod_add_div (m * b) 5).symm
    rw [hb] at h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun r : ℕ => (r : ℝ)) h
  have hsmall : w (5 * (↑(m * b / 5 : ℕ) : ℝ)) < w 1 := by
    rw [w.map_one, w.map_mul]
    exact (mul_le_of_le_one_right zero_le (nat_valuation_le_one w _)).trans_lt h5
  have hm1 : w (m : ℝ) = 1 := by
    apply le_antisymm (nat_valuation_le_one w m)
    calc
      1 = w ((m : ℝ) * (b : ℝ)) := by
        rw [hprod, w.map_add_eq_of_lt_left hsmall, w.map_one]
      _ ≤ w (m : ℝ) := by
        rw [w.map_mul]
        exact mul_le_of_le_one_right zero_le (nat_valuation_le_one w b)
  exact ⟨k, by rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, w.map_mul,
    w.map_pow, hm1, mul_one]⟩

/-- A valuation making 5 small takes only integral powers of its value on nonzero rationals. -/
theorem rational_valuation_power (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    (q : ℚ) (hq : q ≠ 0) : ∃ k : ℤ, w (q : ℝ) = w 5 ^ k := by
  have h5ne : w 5 ≠ 0 := w.ne_zero_iff.mpr (by simp)
  obtain ⟨a, ha⟩ := nat_valuation_power w h5 q.num.natAbs
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))
  obtain ⟨b, hb⟩ := nat_valuation_power w h5 q.den q.den_ne_zero
  have hnum : w (q.num : ℝ) = w 5 ^ a := by
    rcases Int.natAbs_eq q.num with h | h
    · rw [h, Int.cast_natCast, ha]
    · rw [h, Int.cast_neg, Int.cast_natCast, w.map_neg, ha]
  refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
  rw [Rat.cast_def, w.map_div, hnum, hb, zpow_sub₀ h5ne, zpow_natCast, zpow_natCast]

/-- The nonzero terms have distinct valuations, with exponents distinguished modulo N. -/
theorem power_independent (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : w u ^ N = w 5)
    (p : Polynomial ℚ) (hp : p ≠ 0) (hdeg : p.natDegree < N) :
    Polynomial.aeval u p ≠ 0 := by
  have hu0 : w u ≠ 0 := by
    intro h
    rw [h, zero_pow hN.ne'] at hu
    exact (w.ne_zero_iff.mpr (by simp : (5 : ℝ) ≠ 0)) hu.symm
  have hu1 : w u ≠ 1 := by
    intro h
    rw [h, one_pow] at hu
    exact h5.ne hu.symm
  let f : ℕ → ℝ := fun i => (p.coeff i : ℝ) * u ^ i
  have hval (i : ℕ) (hi : i ∈ p.support) :
      ∃ k : ℤ, w (f i) = w u ^ ((i : ℤ) + (N : ℤ) * k) := by
    obtain ⟨k, hk⟩ := rational_valuation_power w h5 (p.coeff i)
      (Polynomial.mem_support_iff.mp hi)
    refine ⟨k, ?_⟩
    dsimp only [f]
    rw [w.map_mul, w.map_pow, hk, zpow_add₀ hu0, zpow_mul, zpow_natCast,
      zpow_natCast, hu, mul_comm]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support (fun i => w (f i))
    (Polynomial.support_nonempty.mpr hp)
  obtain ⟨l, hl⟩ := hval j hj
  have hjN := (Polynomial.le_natDegree_of_mem_supp j hj).trans_lt hdeg
  have hlt : ∀ i ∈ p.support \ {j}, w (f i) < w (f j) := by
    intro i hi
    obtain ⟨his, hij⟩ := Finset.mem_sdiff.mp hi
    refine lt_of_le_of_ne (hmax i his) ?_
    intro h
    obtain ⟨k, hk⟩ := hval i his
    have hiN := (Polynomial.le_natDegree_of_mem_supp i his).trans_lt hdeg
    rw [hk, hl] at h
    have hexp := zpow_right_injective₀ (zero_lt_iff.mpr hu0) hu1 h
    have hmod := congrArg (fun t : ℤ => t % (N : ℤ)) hexp
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt hiN,
      Nat.mod_eq_of_lt hjN, Int.natCast_inj] at hmod
    exact hij (Finset.mem_singleton.mpr hmod)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change (∑ i ∈ p.support, f i) ≠ 0
  apply w.ne_zero_iff.mp
  rw [w.map_sum_eq_of_lt hj hlt, hl]
  exact zpow_ne_zero _ hu0

end BoundaryPacking

namespace BoundaryPacking

/-- Extend the condition that 5 is a nonunit in the integers to a valuation ring of ℝ. -/
theorem valuation_five : ∃ A : ValuationSubring ℝ, A.valuation 5 < 1 := by
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  let e : ℤ ≃+* f.range := RingEquiv.ofLeftInverse (f := f) (Function.leftInverse_invFun hf)
  have h5 : ¬IsUnit (5 : f.range) := by
    intro h
    have h' : IsUnit (5 : ℤ) := by simpa only [map_ofNat] using h.map e.symm
    exact (show (5 : ℤ).natAbs ≠ 1 by decide) (Int.isUnit_iff_natAbs_eq.mp h')
  obtain ⟨A, _, hA⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := f.range) _ (Ideal.span_singleton_ne_top h5)
  refine ⟨A, A.mem_nonunits_iff.mp (hA ?_)⟩
  exact ⟨5, Ideal.subset_span rfl, map_ofNat f.range.subtype 5⟩

open Polynomial in
/-- The degree obstruction survives a rational translation of the coordinate. -/
theorem power_shift {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation ℝ Γ) (h5 : w 5 < 1) {N : ℕ} (hN : 0 < N)
    {z : ℝ} {c : ℚ} (hu : w (z - (c : ℝ)) ^ N = w 5)
    (p : Polynomial ℚ) (hp : p ≠ 0) (hdeg : p.natDegree < N) :
    Polynomial.aeval z p ≠ 0 := by
  have hd : (p.comp (X + C c)).natDegree < N := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact hdeg
  have h := power_independent w h5 hN hu (p.comp (X + C c))
    (comp_X_add_C_ne_zero_iff.mpr hp) hd
  rw [aeval_comp, map_add, aeval_X, aeval_C] at h
  change aeval (z - (c : ℝ) + (c : ℝ)) p ≠ 0 at h
  rwa [sub_add_cancel] at h

end BoundaryPacking

namespace BoundaryPacking

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

def ChainData (w : Valuation ℝ Γ) (m : ℕ) (a b H : ℕ → ℝ) : Prop :=
  H 1 = -42/5 ∧ w (a 1 - 7) ≤ w 5 ^ 5 ∧ w (b 1 - 30) ≤ w 5 ^ 4 ∧
    ∀ i, 2 ≤ i → i ≤ m →
      w (H i - H (i-1) - 1) ≤ w 5 ^ 2 ∧
      w (a i * (H i + H (i-1)) + 2 * b i - 1) ≤ w 5 ^ 2 ∧
      w (a i - 1) ≤ w 5 ^ 2

def FloorEquations (m : ℕ) (a b z : ℕ → ℝ) (s : ℝ) : Prop :=
  z 0 = 0 ∧ ∀ i, 1 ≤ i → i ≤ m →
    (z i - z (i-1)) ^ 2 + (a i * (z i + z (i-1)) + 2 * b i) ^ 2 = 4 * s

/-- Eliminate the common squared separation by subtracting the equation
at the left tip. Run the chain in reverse, from the known right tip. -/
theorem reverse_chain (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {m : ℕ} {a b H z : ℕ → ℝ} {s : ℝ} (hm : 2 ≤ m)
    (hc : ChainData w m a b H) (he : FloorEquations m a b z s)
    (hend : z m = H m) :
    NearChain w (fun k => z (m-k) - H (m-k)) (m-1) := by
  obtain ⟨hH,ha,hb,hd⟩ := hc
  let u := fun k => z (m-k) - H (m-k)
  refine ⟨by simp [hend], ?_⟩
  intro M hM hu k hk
  change ∀ j ≤ m-1, w (u j) ≤ M at hu
  change w (residue (u k) (u (k+1))) ≤ _
  have hfirst : w (4*s - 72) ≤ w 5 ^ 2 * M ^ 2 := by
    have eq := he.2 1 le_rfl (by omega)
    rw [show (1:ℕ)-1 = 0 by decide,he.1,sub_zero,add_zero] at eq
    rw [← eq]
    refine first_chain_bound w h5 hM (hu (m-1) le_rfl) ?_ ha hb
    dsimp only [u]
    rw [show m-(m-1) = 1 by omega,hH]
    ring
  let i := m-k
  have hi : 2 ≤ i := by dsimp only [i]; omega
  have hi' : i ≤ m := Nat.sub_le _ _
  obtain ⟨hD,hE,hA⟩ := hd i hi hi'
  have hn := next_chain_bound w h5 hM (hu k (by omega)) (hu (k+1) (by omega)) hD hE hA
  have heq : (H i - H (i-1) + u k - u (k+1)) ^ 2 +
      (a i * (H i + H (i-1)) + 2 * b i + a i * (u k + u (k+1))) ^ 2 = 4*s := by
    rw [← he.2 i (by omega) hi']
    have uk : u k = z i - H i := rfl
    have uk' : u (k+1) = z (i-1) - H (i-1) := by
      dsimp only [i,u]
      rw [Nat.sub_sub]
    rw [uk,uk']
    ring
  rw [heq] at hn
  have hsub := w.map_sub_le hfirst hn
  rw [show 4*s - 72 - (4*s - (2 + 4*u k + 2*u k^2 + 2*u (k+1)^2)) =
      2 * residue (u k) (u (k+1)) by unfold residue; ring,
    w.map_mul, two_unit w h5, one_mul] at hsub
  exact hsub

theorem degree_of_floor (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {m : ℕ} {a b H z : ℕ → ℝ} {s : ℝ} (hm : 2 ≤ m)
    (hc : ChainData w m a b H) (he : FloorEquations m a b z s)
    (hend : z m = H m) (p : Polynomial ℚ) (hp : p ≠ 0)
    (hdeg : p.natDegree < 2 ^ (m-1)) : Polynomial.aeval (z 1) p ≠ 0 := by
  have h := chain_power w h5 (show 0 < m - 1 by omega)
    (reverse_chain w h5 hm hc he hend)
  rw [show m-(m-1) = 1 by omega,hc.1] at h
  refine power_shift w h5 (c := (-42/5 : ℚ)) (Nat.pow_pos (by decide)) ?_ p hp hdeg
  simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using h

end BoundaryPacking

namespace BoundaryPacking
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem nv_nat (w : Valuation ℝ Γ) (n : ℕ) : w (n : ℝ) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero,w.map_zero]; exact zero_le
  | succ n h => rw [Nat.cast_succ]; exact w.map_add_le h w.map_one.le

theorem nv_mul (w : Valuation ℝ Γ) {x y : ℝ} {c : Γ} (hx : w x ≤ c) (hy : w y ≤ 1) :
    w (x*y) ≤ c := by
  rw [w.map_mul]
  exact (mul_le_of_le_one_right zero_le hy).trans hx

theorem nv_lr (w : Valuation ℝ Γ) (i : ℕ) : w (5 * (lr i : ℝ)) ≤ 1 := by
  have h42 : w 42 ≤ 1 := by simpa only [Nat.cast_ofNat] using nv_nat w 42
  have h5 : w 5 ≤ 1 := by simpa only [Nat.cast_ofNat] using nv_nat w 5
  rw [show 5 * (lr i : ℝ) = 5*((i:ℝ)-1) - 42 by unfold lr; push_cast; ring]
  exact w.map_sub_le (nv_mul w h5 (w.map_sub_le (nv_nat w i) w.map_one.le)) h42

private theorem nv_weight (w : Valuation ℝ Γ) (m : ℕ) :
    w (weight m : ℝ) ≤ w 5 ^ 5 := by
  have h : w 32000 ≤ 1 := by simpa only [Nat.cast_ofNat] using nv_nat w 32000
  rw [show (weight m : ℝ) = (5:ℝ)^5 * (32000 * (m:ℝ)^3) by unfold weight; push_cast; ring]
  apply nv_mul w (w.map_pow 5 5).le
  apply nv_mul w h
  rw [w.map_pow]
  exact pow_le_one₀ zero_le (nv_nat w m)

private theorem nv_K_mul (w : Valuation ℝ Γ) (m : ℕ) {r : ℝ} (hr : w (5*r) ≤ 1) :
    w ((bigK m : ℝ) * r) ≤ w 5 ^ 5 := by
  have h : w 20000 ≤ 1 := by simpa only [Nat.cast_ofNat] using nv_nat w 20000
  rw [show (bigK m : ℝ)*r = (weight m : ℝ) * (20000 * (m:ℝ)^5 * (5*r)) by
    unfold bigK; push_cast; ring]
  refine nv_mul w (nv_weight w m) (nv_mul w (nv_mul w h ?_) hr)
  rw [w.map_pow]
  exact pow_le_one₀ zero_le (nv_nat w m)

private theorem nv_approx (w : Valuation ℝ Γ) (h5 : w 5 < 1) (m : ℕ)
    {x r : ℝ} (hx : w x ≤ w 5 ^ 5) (hr : w (5*r) ≤ 1) :
    w ((x+r)/(1+(bigK m : ℝ)) - r) ≤ w 5 ^ 5 := by
  have hK : w (bigK m : ℝ) < w 1 := by
    have h := nv_K_mul w m (r := 1) (by rw [mul_one]; exact h5.le)
    rw [mul_one] at h
    rw [w.map_one]
    exact h.trans_lt (by simpa using pow_lt_pow_left₀ h5 zero_le (n:=5) (by decide))
  have he : w (1+(bigK m : ℝ)) = 1 := (w.map_add_eq_of_lt_left hK).trans w.map_one
  have hn : 1+(bigK m : ℝ) ≠ 0 := w.ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  rw [show (x+r)/(1+(bigK m : ℝ))-r = (x-(bigK m : ℝ)*r)/(1+(bigK m : ℝ)) by
    rw [div_sub' hn]; congr 1; ring, w.map_div,he,div_one]
  exact w.map_sub_le hx (nv_K_mul w m hr)

theorem nv_length (w : Valuation ℝ Γ) (h5 : w 5 < 1) (m : ℕ) :
    w ((lenQ m : ℝ) - (lr m : ℝ)) ≤ w 5 ^ 5 := by
  have h : w 10 ≤ 1 := by simpa only [Nat.cast_ofNat] using nv_nat w 10
  simp only [lenQ,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,
    Rat.cast_natCast]
  apply nv_approx w h5 m _ (nv_lr w m)
  apply nv_K_mul
  rw [show (5:ℝ)*(2*(m:ℝ)) = 10*(m:ℝ) by ring]
  exact nv_mul w h (nv_nat w m)

theorem nv_lines (w : Valuation ℝ Γ) (h5 : w 5 < 1) (m i : ℕ) :
    w ((lineA m i : ℝ) - (ar i : ℝ)) ≤ w 5 ^ 5 ∧
    w ((lineB m i : ℝ) - (br i : ℝ)) ≤ w 5 ^ 5 := by
  have h₂ : w 2 ≤ 1 := by simpa only [Nat.cast_ofNat] using nv_nat w 2
  have hv : w (centerQ i : ℝ) ≤ 1 := by
    unfold centerQ
    push_cast
    exact w.map_sub_le (nv_mul w h₂ (nv_nat w i)) w.map_one.le
  have h₀ : w 1000 ≤ 1 := by simpa only [Nat.cast_ofNat] using nv_nat w 1000
  simp only [lineA,lineB,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,
    Rat.cast_neg,Rat.cast_natCast,Rat.cast_pow]
  constructor
  · refine nv_approx w h5 m (nv_mul w (nv_weight w m) (nv_mul w ?_ hv)) ?_
    · rw [w.map_neg]; exact h₂
    · unfold ar
      split
      · norm_num
        simpa only [Nat.cast_ofNat] using nv_nat w 35
      · norm_num
        exact h5.le
  · refine nv_approx w h5 m (nv_mul w (nv_weight w m) (w.map_add_le (nv_mul w h₀ ?_) ?_)) ?_
    · rw [w.map_pow]; exact pow_le_one₀ zero_le (nv_nat w m)
    · rw [w.map_pow]; exact pow_le_one₀ zero_le hv
    · unfold br
      split
      · norm_num
        simpa only [Nat.cast_ofNat] using nv_nat w 150
      · push_cast
        rw [show (5:ℝ)*(42/5-((i:ℝ)-2)) = 42 - 5*((i:ℝ)-2) by ring]
        exact w.map_sub_le (by simpa only [Nat.cast_ofNat] using nv_nat w 42)
          (nv_mul w h5.le (w.map_sub_le (nv_nat w i) h₂))

end BoundaryPacking

namespace BoundaryPacking

noncomputable def offsets (m i : ℕ) : ℝ :=
  if i = m then (lenQ m : ℝ) else (lr i : ℝ)

theorem data_of_params {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation ℝ Γ) (h5 : w 5 < 1) {m : ℕ} (hm : 2 ≤ m) :
    ChainData w m (fun i => lineA m i) (fun i => lineB m i) (offsets m) := by
  obtain ⟨ha,hb⟩ := nv_lines w h5 m 1
  simp only [ar,br,if_true,Rat.cast_ofNat] at ha hb
  have weaken (k : ℕ) (hk : k ≤ 5) : w 5 ^ 5 ≤ w 5 ^ k :=
    pow_le_pow_of_le_one zero_le h5.le hk
  refine ⟨?_,ha,hb.trans (weaken 4 (by decide)),?_⟩
  · simp [offsets, show 1 ≠ m by omega, lr]
  intro i hi him
  obtain ⟨hA,hB⟩ := nv_lines w h5 m i
  have hi' : i ≠ 1 := by omega
  simp only [ar, br, if_neg hi', Rat.cast_one] at hA hB
  have hprev : offsets m (i-1) = lr (i-1) := if_neg (by omega)
  have herr : w (offsets m i - (lr i : ℝ)) ≤ w 5 ^ 5 := by
    unfold offsets
    split
    · next h => rw [h]; exact nv_length w h5 m
    · rw [sub_self,w.map_zero]; exact zero_le
  have hd : (lr i : ℝ) - (lr (i-1) : ℝ) = 1 := by
    unfold lr
    push_cast [show 1 ≤ i by omega]
    ring
  have hbe : ((42/5 - ((i : ℚ) - 2) : ℚ) : ℝ) = -(lr (i-1) : ℝ) := by
    unfold lr
    push_cast [show 1 ≤ i by omega]
    ring
  rw [hbe] at hB
  have hD : w (offsets m i - offsets m (i-1) - 1) ≤ w 5 ^ 2 := by
    rw [hprev,show offsets m i - (lr (i-1):ℝ) - 1 = offsets m i - (lr i : ℝ) by
      rw [← hd]; ring]
    exact herr.trans (weaken 2 (by decide))
  refine ⟨hD,?_,hA.trans (weaken 2 (by decide))⟩
  let A : ℝ := lineA m i
  let B : ℝ := lineB m i
  let r : ℝ := lr (i-1)
  let t : ℝ := lr i
  have hA1 : w A ≤ 1 := by
    rw [show A = A - 1 + 1 by ring]
    exact w.map_add_le (hA.trans (pow_le_one₀ zero_le h5.le)) w.map_one.le
  have hmul : w ((A-1)*(t+r)) ≤ w 5 ^ 2 := by
    have p5 : 0 < w 5 := zero_lt_iff.mpr (w.ne_zero_iff.mpr (by norm_num))
    apply (mul_le_mul_iff_right₀ p5).mp
    rw [← w.map_mul, show 5*((A-1)*(t+r)) = (A-1)*(5*t+5*r) by ring,
      show w 5 * w 5 ^ 2 = w 5 ^ 3 by exact (pow_succ' (w 5) 2).symm ]
    exact nv_mul w (hA.trans (weaken 3 (by decide)))
      (w.map_add_le (nv_lr w i) (nv_lr w (i-1)))
  have hsum := w.map_add_le (w.map_add_le hmul
    (nv_mul w (herr.trans (weaken 2 (by decide))) hA1))
    (nv_mul w (hB.trans (weaken 2 (by decide))) (two_unit w h5).le)
  rw [hprev]
  change w (A*(offsets m i+r)+2*B-1) ≤ _
  have htr : t-r=1 := hd
  rw [show A*(offsets m i+r)+2*B-1 =
      (A-1)*(t+r) + (offsets m i-t)*A + (B - -r)*2 by rw [sub_eq_iff_eq_add.mp htr]; ring]
  exact hsum

theorem family_degree {m : ℕ} {z : ℕ → ℝ} {s : ℝ} (hm : 2 ≤ m)
    (he : FloorEquations m (fun i => lineA m i) (fun i => lineB m i) z s)
    (hend : z m = lenQ m) (p : Polynomial ℚ) (hp : p ≠ 0)
    (hdeg : p.natDegree < 2 ^ (m-1)) : Polynomial.aeval (z 1) p ≠ 0 := by
  obtain ⟨V,h5⟩ := valuation_five
  have h := data_of_params V.valuation h5 hm
  exact degree_of_floor V.valuation h5 hm h he (by simpa [offsets] using hend) p hp hdeg

end BoundaryPacking

/-!
Move the outermost points to the polygon tips. This preserves all adjacent
lower bounds. Every other point is free to move a short way along its own
facet, so optimality forces all consecutive distances to agree. Each upper
point is then horizontally midway between its two floor neighbors.
-/

namespace BoundaryPacking

variable {m : ℕ} {a b x y : ℕ → ℝ} {L s : ℝ} {B : Set (ℝ × ℝ)}

private theorem tight_columns (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100)
    (h : HullGeometry m L a b B)
    (hb : ∀ i, i ≤ 2*m → (x i, y i) ∈ B)
    (hord : ∀ i, i < 2*m → x i ≤ x (i+1))
    (htrial : (L / ↑(2*m : ℕ))^2 + spacingLo m ^ 2 ≤ s)
    (hdist : ∀ i, i < 2*m → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2) :
    s < 3 ∧ (∀ i, i ≤ 2*m → 0 ≤ y i ∧ y i ≤ spacingHi m) ∧
    (∀ j, j ≤ 2*m → |x j - (j : ℝ)| ≤ 1/10) ∧
    (∀ i, i < 2*m → 9/10 ≤ x (i+1) - x i) ∧
    (∀ j, j ≤ 2*m → (j % 2 = 0 → y j < 2/5 * spacingEpsilon m) ∧
      (j % 2 = 1 → 3/5 * spacingEpsilon m < y j)) := by
  have hx : ∀ i, i ≤ 2*m → 0 ≤ x i ∧ x i ≤ L := by
    intro i hi
    obtain ⟨h₁, h₂, _⟩ := h.bounds _ _ (hb i hi)
    exact ⟨h₁, h₂⟩
  have hy : ∀ i, i ≤ 2*m → 0 ≤ y i ∧ y i ≤ spacingHi m := by
    intro i hi
    obtain ⟨_, _, h₁, h₂, _⟩ := h.bounds _ _ (hb i hi)
    exact ⟨h₁, h₂⟩
  have hcap := (h.bounds _ _ (hb 0 (Nat.zero_le _))).2.2.2.2
  have hc := spacing hm hL hx hy hord hcap (fun i hi => htrial.trans (hdist i hi))
  refine ⟨?_, hy, hc⟩
  obtain ⟨he, he', _, ht, _⟩ := spacing_parameters hm
  have hH : spacingHi m ≤ 1/100 := by
    unfold spacingHi
    linarith only [he', mul_le_mul_of_nonneg_left ht he.le]
  have hn : 0 < 2*m := by omega
  have h1 := (abs_le.mp (hc.1 1 hn)).2
  rw [Nat.cast_one] at h1
  have hxx : (x 1 - x 0)^2 ≤ (11/10 : ℝ)^2 := by
    apply sq_le_sq' <;> linarith only [h1, (hx 0 hn.le).1, hord 0 hn]
  have hyy : (y 1 - y 0)^2 ≤ (1/100 : ℝ)^2 := by
    obtain ⟨hy0, hy0'⟩ := hy 0 hn.le
    obtain ⟨hy1, hy1'⟩ := hy 1 hn
    apply sq_le_sq' <;> linarith only [hy0, hy0', hy1, hy1', hH]
  linarith only [hdist 0 hn, hxx, hyy]

/-- Even heights can only decrease and the odd heights stay fixed.
Horizontal gaps can only increase. -/
private theorem tight_tips (hm : 2 ≤ m) (h : HullGeometry m L a b B)
    (hb : ∀ i, i ≤ 2*m → (x i, y i) ∈ B)
    (hord : ∀ i, i < 2*m → x i ≤ x (i+1))
    (hdist : ∀ i, i < 2*m → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2)
    (halt : ∀ j, j ≤ 2*m → (j % 2 = 0 → y j < 2/5 * spacingEpsilon m) ∧
      (j % 2 = 1 → 3/5 * spacingEpsilon m < y j)) :
    ∃ X Y : ℕ → ℝ, X 0 = 0 ∧ X (2*m) = L ∧ X 2 = x 2 ∧ Y 0 = 0 ∧ Y (2*m) = 0 ∧
      (∀ i, i ≤ 2*m → (X i, Y i) ∈ B) ∧ (∀ i, i < 2*m → X i ≤ X (i+1)) ∧
      ∀ i, i < 2*m → s ≤ (X (i+1) - X i)^2 + (Y (i+1) - Y i)^2 := by
  let X := fun i : ℕ => if i = 0 then 0 else if i = 2*m then L else x i
  let Y := fun i : ℕ => if i = 0 ∨ i = 2*m then 0 else y i
  have hn : 2*m ≠ 0 := by omega
  have hl : 0 ≤ L := by
    obtain ⟨h₁,h₂,_⟩ := h.bounds _ _ (hb 0 (Nat.zero_le _))
    exact h₁.trans h₂
  have hX : ∀ i, i < 2*m → x (i+1) - x i ≤ X (i+1) - X i := by
    intro i hi
    have ha : X i ≤ x i := by
      by_cases h0 : i = 0
      · simpa [X,h0] using (h.bounds _ _ (hb i hi.le)).1
      · simp [X,h0,hi.ne]
    have hb' : x (i+1) ≤ X (i+1) := by
      by_cases hN : i+1 = 2*m
      · simpa [X,hN,hn] using (h.bounds _ _ (hb (i+1) hi)).2.1
      · simp [X,hN]
    linarith only [ha, hb']
  have hY : ∀ i, i ≤ 2*m → Y i ≤ y i := by
    intro i hi
    unfold Y
    split
    · exact (h.bounds _ _ (hb i hi)).2.2.1
    · exact le_rfl
  have hodd : ∀ i, i ≤ 2*m → i % 2 = 1 → Y i = y i := by
    intro i _ hi
    unfold Y
    rw [if_neg (by omega : ¬(i = 0 ∨ i = 2*m))]
  have he := (spacing_parameters hm).1
  refine ⟨X, Y, by simp [X], by simp [X,hn], by simp [X,show 2 ≠ 2*m by omega],
    by simp [Y], by simp [Y], ?_, ?_, ?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · simpa [X,Y,h0] using h.floor 0 le_rfl hl
    by_cases hN : i = 2*m
    · simpa [X,Y,hN,hn] using h.floor L hl le_rfl
    simpa [X,Y,h0,hN] using hb i hi
  · intro i hi
    linarith only [hX i hi, hord i hi]
  · intro i hi
    refine (hdist i hi).trans (add_le_add ?_ ?_)
    · apply sq_le_sq' <;> linarith only [hX i hi, hord i hi]
    · by_cases hi' : i % 2 = 0
      · have ha := (halt i hi.le).1 hi'
        have hb' := (halt (i+1) hi).2 (by omega)
        rw [hodd (i+1) hi (by omega)]
        apply sq_le_sq' <;> linarith only [ha, hb', hY i hi.le, he]
      · have ha := (halt i hi.le).2 (by omega)
        have hb' := (halt (i+1) hi).1 (by omega)
        rw [hodd i hi.le (by omega), show (Y (i+1) - y i)^2 = (y i - Y (i+1))^2 by ring]
        apply sq_le_sq' <;> linarith only [ha, hb', hY (i+1) hi, he]

private theorem tight_facets (hm : 2 ≤ m) (h : HullGeometry m L a b B)
    (hslope : ∀ i, 1 ≤ i → i ≤ m → |a i| ≤ 1)
    (hb : ∀ i, i ≤ 2*m → (x i, y i) ∈ B)
    (h0 : y 0 = 0) (hN : y (2*m) = 0)
    (hoff : ∀ j, j ≤ 2*m → |x j - (j : ℝ)| ≤ 1/10)
    (hg : ∀ i, i < 2*m → 9/10 ≤ x (i+1) - x i)
    (halt : ∀ j, j ≤ 2*m → (j % 2 = 0 → y j < 2/5 * spacingEpsilon m) ∧
      (j % 2 = 1 → 3/5 * spacingEpsilon m < y j)) :
    (∀ i, i ≤ m → y (2*i) = 0) ∧
    (∀ i, 1 ≤ i → i ≤ m → y (2*i-1) = a i * x (2*i-1) + b i) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ j, 0 < j → j < 2*m → ∀ dx : ℝ, |dx| < ρ →
      ∃ v : ℝ, (x j + dx, v) ∈ B ∧ |v - y j| ≤ |dx|) := by
  have hinner : ∀ j, 0 < j → j < 2*m → 9/10 ≤ x j ∧ x j ≤ L - 4/5 := by
    intro j hj hj'
    have hprev := hg (j-1) (by omega)
    rw [Nat.sub_add_cancel hj] at hprev
    have hleft := (h.bounds _ _ (hb (j-1) (by omega))).1
    have hright := (h.bounds _ _ (hb (j+1) hj')).2.1
    exact ⟨by linarith only [hprev, hleft], by linarith only [hg j hj', hright]⟩
  obtain ⟨he, _, _, ht, _⟩ := spacing_parameters hm
  have heven : ∀ i, i ≤ m → y (2*i) = 0 := by
    intro i hi
    by_cases hi0 : i = 0
    · simpa [hi0] using h0
    by_cases him : i = m
    · simpa [him] using hN
    have h' := hinner (2*i) (by omega) (by omega)
    apply h.low _ _ (hb (2*i) (by omega)) h'.1 h'.2
    unfold spacingLo
    linarith only [(halt (2*i) (by omega)).1 (by omega),
      he, mul_le_mul_of_nonneg_left ht he.le]
  have hc : ∀ i, 1 ≤ i → i ≤ m → |x (2*i-1) - roofCenter i| ≤ 1/10 := by
    intro i hi him
    have hf := hoff (2*i-1) (by omega)
    rw [Nat.cast_sub (show 1 ≤ 2*i by omega), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] at hf
    exact hf
  have hodd : ∀ i, 1 ≤ i → i ≤ m → y (2*i-1) = a i * x (2*i-1) + b i := by
    intro i hi him
    apply h.high i hi him _ _ (hb (2*i-1) (by omega)) ((hc i hi him).trans (by norm_num))
    linarith only [he, (halt (2*i-1) (by omega)).2 (by omega)]
  refine ⟨heven, hodd, 1/10, by norm_num, ?_⟩
  intro j hj hj' dx hdx
  obtain ⟨hdx₁, hdx₂⟩ := abs_lt.mp hdx
  by_cases hjp : j % 2 = 0
  · have hf := heven (j/2) (by omega)
    rw [show 2*(j/2) = j by omega] at hf
    obtain ⟨hx₁,hx₂⟩ := hinner j hj hj'
    refine ⟨0, h.floor _ (by linarith only [hx₁, hdx₁]) (by linarith only [hx₂, hdx₂]), ?_⟩
    simpa [hf] using abs_nonneg dx
  · let i := (j+1)/2
    have hi : 1 ≤ i := by unfold i; omega
    have him : i ≤ m := by unfold i; omega
    have hji : 2*i-1 = j := by unfold i; omega
    have hc' := hc i hi him
    have hodd' := hodd i hi him
    rw [hji] at hc' hodd'
    obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc'
    have hwin : |x j + dx - roofCenter i| ≤ 1/4 := by
      apply abs_le.mpr
      constructor <;> linarith only [hdx₁, hdx₂, hc₁, hc₂]
    refine ⟨_, (h.roof i hi him _ hwin).1, ?_⟩
    rw [hodd', show a i * (x j + dx) + b i - (a i * x j + b i) = a i * dx by ring,
      abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hslope i hi him) (abs_nonneg dx)

/-- Eliminate the odd point from the two tight equations using
nonnegativity of both horizontal gaps. -/
private theorem tight_midpoint {u v w t a b s : ℝ}
    (hleft : u ≤ v) (hright : v ≤ w)
    (h₁ : (v-u)^2 + t^2 = s) (h₂ : (w-v)^2 + t^2 = s)
    (hy : t = a*v + b) :
    (w-u)^2 + (a*(w+u)+2*b)^2 = 4*s := by
  have he : v-u = w-v := (sq_eq_sq₀ (sub_nonneg.mpr hleft) (sub_nonneg.mpr hright)).mp
    (by linarith only [h₁, h₂])
  have hd : w-u = 2*(v-u) := by linarith only [he]
  have ht : a*(w+u)+2*b = 2*t := by
    rw [show w+u = 2*v by linarith only [he], hy]
    ring
  rw [hd, ht]
  linarith only [h₁]

private theorem tight_equations (hx : x 0 = 0)
    (hord : ∀ i, i < 2*m → x i ≤ x (i+1))
    (heven : ∀ i, i ≤ m → y (2*i) = 0)
    (hodd : ∀ i, 1 ≤ i → i ≤ m → y (2*i-1) = a i * x (2*i-1) + b i)
    (ht : ∀ i, i < 2*m → (x (i+1) - x i)^2 + (y (i+1) - y i)^2 = s) :
    FloorEquations m a b (fun i => x (2*i)) s := by
  refine ⟨by simpa using hx, ?_⟩
  intro i hi him
  have he₁ : 2*(i-1)+1 = 2*i-1 := by omega
  have he₂ : 2*i-1+1 = 2*i := by omega
  have hl := hord (2*(i-1)) (by omega)
  have hr := hord (2*i-1) (by omega)
  have hd₁ := ht (2*(i-1)) (by omega)
  have hd₂ := ht (2*i-1) (by omega)
  rw [he₁] at hl hd₁
  rw [he₂] at hr hd₂
  rw [heven (i-1) (by omega), sub_zero] at hd₁
  rw [heven i him, zero_sub, neg_sq] at hd₂
  exact tight_midpoint hl hr hd₁ hd₂ (hodd i hi him)

/-- Every optimal ordered placement produces floor equations with the
original abscissa at index two as the first unknown. -/
theorem floor_of_optimal (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100)
    (h : HullGeometry m L a b B)
    (hslope : ∀ i, 1 ≤ i → i ≤ m → |a i| ≤ 1)
    (hb : ∀ i, i ≤ 2*m → (x i, y i) ∈ B)
    (hord : ∀ i, i < 2*m → x i ≤ x (i+1))
    (htrial : (L / ↑(2*m : ℕ))^2 + spacingLo m ^ 2 ≤ s)
    (hdist : ∀ i, i < 2*m → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2)
    (hopt : ∀ (x' y' : ℕ → ℝ) (s' : ℝ), (∀ j, j ≤ 2*m → (x' j,y' j) ∈ B) →
      (∀ i j, i ≤ 2*m → j ≤ 2*m → i ≠ j → s' ≤ (x' j - x' i)^2 + (y' j - y' i)^2) →
      s' ≤ s) :
    ∃ z : ℕ → ℝ, z 1 = x 2 ∧ z m = L ∧ FloorEquations m a b z s := by
  obtain ⟨_, _, _, _, halt⟩ := tight_columns hm hL h hb hord htrial hdist
  obtain ⟨X,Y,hx₀,hxN,hx₂,hy₀,hyN,hB,ho,hd⟩ := tight_tips hm h hb hord hdist halt
  obtain ⟨hs,hy,hoff,hg,halt'⟩ := tight_columns hm hL h hB ho htrial hd
  obtain ⟨heven,hodd,hlocal⟩ := tight_facets hm h hslope hB hy₀ hyN hoff hg halt'
  refine ⟨fun i => X (2*i), hx₂, hxN, tight_equations hx₀ ho heven hodd ?_⟩
  intro i hi
  refine le_antisymm ?_ (hd i hi)
  by_contra hstrict
  obtain ⟨x',y',s',hs',hb',hp⟩ := spacing_perturb hm hs hg hy hd
    ⟨i, hi, not_le.mp hstrict⟩ (hB 0 (Nat.zero_le _)) (hB (2*m) le_rfl) hlocal
  exact hs'.not_ge (hopt x' y' s' hb' hp)

end BoundaryPacking

namespace BoundaryPacking
open OMA.S_mo_512085

def testInput (m : ℕ) : Input := ⟨polygonQ m, 2*m+1⟩

theorem test_geometry {m : ℕ} (hm : 2 ≤ m) :
    HullGeometry m (lenQ m : ℝ) (fun i => lineA m i) (fun i => lineB m i)
      (frontier (region (testInput m))) ∧ (interior (region (testInput m))).Nonempty := by
  obtain ⟨ha,hb⟩ := lines_close hm
  exact hull_geometry hm (length_close hm) (polygon_data hm (length_close hm) ha hb)

/-- The exponential lower bound holds independently of ties and of the order
in which a solver lists its points. -/
theorem optimal_output {m : ℕ} (hm : 2 ≤ m) {c : PlacementCode}
    {P : Fin (2*m+1) → Point} {s : ℝ}
    (hr : ∀ i, ∃ d : RootDescription × RootDescription,
      c[i.val]? = some d ∧ Represents d.1 (P i).1 ∧ Represents d.2 (P i).2)
    (hf : Feasible (testInput m) P s)
    (ho : ∀ Q t, Feasible (testInput m) Q t → t ≤ s) :
    2 ^ (m-1) ≤ (encodePlacement c).length := by
  have h := (test_geometry hm).1
  have hL := length_close hm
  have hopt (x y : ℕ → ℝ) (t : ℝ)
      (hb : ∀ j, j ≤ 2*m → (x j,y j) ∈ frontier (region (testInput m)))
      (hd : ∀ i j, i ≤ 2*m → j ≤ 2*m → i ≠ j →
        t ≤ (x j-x i)^2 + (y j-y i)^2) : t ≤ s := by
    refine ho (fun i => (x i.val,y i.val)) t ⟨?_,?_⟩
    · exact fun i => hb i.val (Nat.le_of_lt_succ i.isLt)
    · intro i j hne
      exact hd j.val i.val (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt)
        (fun e => hne (Fin.ext e.symm))
  obtain ⟨xt,yt,hbt,hdt⟩ := trial hm hL h
  have htrial := hopt xt yt _ hbt hdt
  obtain ⟨x,y,hb,hord,hd,hmem⟩ := sort_columns (N := 2*m) (P := P) (s := s)
    (B := frontier (region (testInput m))) hf.1 hf.2
  have hslope : ∀ i, 1 ≤ i → i ≤ m → |(lineA m i : ℝ)| ≤ 1 :=
    fun _ hi him => roof_slope (a := fun i => lineA m i) hm (lines_close hm).1 hi him
  obtain ⟨z,hz,hend,he⟩ := floor_of_optimal hm hL h hslope hb hord htrial hd hopt
  obtain ⟨k,hk⟩ := hmem 2 (by omega)
  obtain ⟨d,hdc,hx,_⟩ := hr k
  rw [← hk, ← hz] at hx
  exact placement_length_of_degree (List.mem_of_getElem? hdc) hx
    (one_lt_pow₀ (by decide) (by omega)) (family_degree hm he hend)

end BoundaryPacking

open BoundaryPacking OMA.S_mo_512085

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512085.main) := by
  rintro ⟨solve,hmachine,hspec⟩
  obtain ⟨p,hp⟩ := encoded_output_bound hmachine
  obtain ⟨q,hq⟩ := family_size
  refine growth_contradiction p q (fun m => (encodeInput (testInput m)).length) hq ?_
  intro m hm
  have hn : 2 ≤ (testInput m).pointCount := by change 2 ≤ 2*m+1; omega
  obtain ⟨P,s,_,hr,hf,ho⟩ := hspec (testInput m) hn (test_geometry hm).2
  exact (optimal_output hm (P := P) (s := s) (c := solve (testInput m)) hr hf ho).trans
    (hp (testInput m))
