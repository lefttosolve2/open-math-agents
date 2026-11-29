import InfoTheory.Problems.FiniteStateChannelCapacity
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite-window Markov sources

After the first `M` input symbols, the catalogue's source evolves on its
finite set of length-`M` windows. These formulas include the unique empty
window when `M = 0`. The initial distribution can be arbitrary.
-/

namespace InfoTheory.Solutions.FSC

open InfoTheory.Problems.FiniteStateChannelCapacity
open scoped BigOperators

noncomputable section

variable {kX M : ℕ}

/-- The next window after reading a symbol, including the empty-window case. -/
def advanceWindow (w : Fin M → Fin kX) (a : Fin kX) : Fin M → Fin kX :=
  fun i => if h : i.val + 1 < M then w ⟨i.val + 1, h⟩ else a

/-- The probability of an input word from a given current window. -/
def pathProb (Q : MarkovInput kX M) :
    {n : ℕ} → (Fin M → Fin kX) → (Fin n → Fin kX) → ℝ
  | 0, _, _ => 1
  | _n + 1, w, x => (Q.trans w).pmf (x 0) * pathProb Q (advanceWindow w (x 0)) (Fin.tail x)

private lemma sum_word_succ {α : Type*} [Fintype α] {n : ℕ}
    (f : (Fin (n+1) → α) → ℝ) :
    ∑ x, f x = ∑ a, ∑ y : Fin n → α, f (Fin.cons a y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ (fun _ => rfl)).symm

lemma pathProb_nonneg (Q : MarkovInput kX M) {n : ℕ} (w : Fin M → Fin kX)
    (x : Fin n → Fin kX) : 0 ≤ pathProb Q w x := by
  induction n generalizing w with
  | zero => simp [pathProb]
  | succ n ih => exact mul_nonneg ((Q.trans w).nonneg _) (ih _ _)

lemma pathProb_sum_one (Q : MarkovInput kX M) (n : ℕ) (w : Fin M → Fin kX) :
    ∑ x : Fin n → Fin kX, pathProb Q w x = 1 := by
  induction n generalizing w with
  | zero => simp [pathProb]
  | succ n ih =>
    rw [sum_word_succ]
    simp only [pathProb, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih, mul_one]
    exact (Q.trans w).sum_one

/-- The weight of one symbol when only its projected bit has been specified. -/
def projectedWeight (Q : MarkovInput kX M) (proj : Fin kX → Bool) (b : Bool)
    (w : Fin M → Fin kX) (a : Fin kX) : ℝ :=
  if proj a = b then (Q.trans w).pmf a else 0

/-- Backward action of a symbol matrix on a column of continuation values. -/
def controlOp (Q : MarkovInput kX M) (proj : Fin kX → Bool) (b : Bool) :
    Module.End ℝ ((Fin M → Fin kX) → ℝ) where
  toFun v w := ∑ a, projectedWeight Q proj b w a * v (advanceWindow w a)
  map_add' f g := by
    funext w
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext w
    simp [Finset.mul_sum, mul_left_comm]

/-- Entry `(w,u)` is the mass of projected symbol `b` and next window `u`. -/
def controlMatrix (Q : MarkovInput kX M) (proj : Fin kX → Bool) (b : Bool) :
    Matrix (Fin M → Fin kX) (Fin M → Fin kX) ℝ :=
  fun w u => ∑ a, if advanceWindow w a = u then projectedWeight Q proj b w a else 0

lemma controlOp_eq_mulVec (Q : MarkovInput kX M) (proj : Fin kX → Bool) (b : Bool)
    (v : (Fin M → Fin kX) → ℝ) :
    controlOp Q proj b v = (controlMatrix Q proj b).mulVec v := by
  classical
  funext w
  change _ = ∑ u, (∑ a, if advanceWindow w a = u then projectedWeight Q proj b w a else 0) * v u
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [controlOp]

/-- Probability of observing this projected word from an incoming window. -/
def controlValue (Q : MarkovInput kX M) (proj : Fin kX → Bool) :
    List Bool → (Fin M → Fin kX) → ℝ
  | [] => fun _ => 1
  | b :: bs => controlOp Q proj b (controlValue Q proj bs)

/-- Finite matrix product for an entire projected cylinder. -/
def controlWordMatrix (Q : MarkovInput kX M) (proj : Fin kX → Bool) :
    List Bool → Matrix (Fin M → Fin kX) (Fin M → Fin kX) ℝ
  | [] => 1
  | b :: bs => controlMatrix Q proj b * controlWordMatrix Q proj bs

lemma controlValue_eq_wordMatrix (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (bs : List Bool) :
    controlValue Q proj bs = (controlWordMatrix Q proj bs).mulVec (fun _ => 1) := by
  induction bs with
  | nil => simp [controlWordMatrix, controlValue]
  | cons b bs ih =>
    rw [controlValue, controlOp_eq_mulVec, ih, controlWordMatrix, Matrix.mulVec_mulVec]

lemma controlValue_nonneg (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (bs : List Bool) (w : Fin M → Fin kX) : 0 ≤ controlValue Q proj bs w := by
  induction bs generalizing w with
  | nil => simp [controlValue]
  | cons b bs ih =>
    change 0 ≤ ∑ a, projectedWeight Q proj b w a * controlValue Q proj bs (advanceWindow w a)
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (by unfold projectedWeight; split <;> simp [ProbDist.nonneg]) (ih _)

lemma controlValue_consistent (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (w : Fin M → Fin kX) (bs : List Bool) :
    ∑ b : Bool, controlValue Q proj (bs ++ [b]) w = controlValue Q proj bs w := by
  induction bs generalizing w with
  | nil =>
    change (∑ b : Bool, ∑ a, projectedWeight Q proj b w a * 1) = 1
    rw [Finset.sum_comm]
    simpa [projectedWeight] using (Q.trans w).sum_one
  | cons b bs ih =>
    change (∑ c : Bool, ∑ a, projectedWeight Q proj b w a *
          controlValue Q proj (bs ++ [c]) (advanceWindow w a)) =
        ∑ a, projectedWeight Q proj b w a * controlValue Q proj bs (advanceWindow w a)
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih]

private lemma projectCons_eq {n : ℕ} (proj : Fin kX → Bool) (a : Fin kX)
    (y : Fin n → Fin kX) (b : Fin (n+1) → Bool) :
    (fun i => proj ((Fin.cons a y : Fin (n+1) → Fin kX) i)) = b ↔
      proj a = b 0 ∧ (fun i => proj (y i)) = Fin.tail b := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, funext fun i => by simpa [Fin.tail] using congrFun h i.succ⟩
  · rintro ⟨ha, hy⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa [Fin.tail] using congrFun hy j

lemma controlValue_ofFn_eq_sum (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (b : Fin n → Bool) (w : Fin M → Fin kX) :
    controlValue Q proj (List.ofFn b) w = ∑ x : Fin n → Fin kX,
      if (fun i => proj (x i)) = b then pathProb Q w x else 0 := by
  classical
  induction n generalizing w with
  | zero =>
    have eqall (x : Fin 0 → Fin kX) : (fun i => proj (x i)) = b := Subsingleton.elim _ _
    simp [controlValue, pathProb, eqall]
  | succ n ih =>
    rw [sum_word_succ, List.ofFn_succ]
    change (∑ a, projectedWeight Q proj (b 0) w a *
      controlValue Q proj (List.ofFn (Fin.tail b)) (advanceWindow w a)) = _
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [projectCons_eq, pathProb, Fin.cons_zero, Fin.tail_cons, projectedWeight]
    split_ifs <;> simp_all

lemma controlValue_sum_one (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (w : Fin M → Fin kX) (L : ℕ) :
    ∑ b : Fin L → Bool, controlValue Q proj (List.ofFn b) w = 1 := by
  classical
  simp_rw [controlValue_ofFn_eq_sum]
  rw [Finset.sum_comm]
  simpa using pathProb_sum_one Q L w

/-- Projected law of a fixed number of symbols from a specified current window. -/
def controlDist (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (w : Fin M → Fin kX) (L : ℕ) : ProbDist (Fin L → Bool) where
  pmf b := controlValue Q proj (List.ofFn b) w
  nonneg _ := controlValue_nonneg Q proj _ w
  sum_one := controlValue_sum_one Q proj w L

/-- A single nonzero linear relation holds for *every* incoming window.
It therefore holds after every past history and after arbitrary mixing. -/
theorem exists_returnWord_annihilator (Q : MarkovInput kX M) (proj : Fin kX → Bool) :
    ∃ m : ℕ, ∃ u : Fin m → ℝ, (∃ i, u i ≠ 0) ∧ ∀ n (w : Fin M → Fin kX),
      ∑ i, u i * controlValue Q proj (true :: (List.replicate (n+i.val) false ++ [true])) w = 0 := by
  classical
  let V := (Fin M → Fin kX) → ℝ
  let m := Module.finrank ℝ V + 1
  let g (n : ℕ) : V := controlValue Q proj (List.replicate n false ++ [true])
  have hg (n : ℕ) : g (n+1) = controlOp Q proj false (g n) := by
    simp [g, List.replicate_succ, controlValue]
  have hd : ¬ LinearIndependent ℝ (fun i : Fin m => g i.val) := by
    intro hi
    have h := hi.fintype_card_le_finrank
    simp [m] at h
  obtain ⟨u, hzero, hu⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨m, u, hu, ?_⟩
  have hrel (n : ℕ) : ∑ i : Fin m, u i • g (n+i.val) = 0 := by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      have h := congrArg (controlOp Q proj false) ih
      simpa only [map_sum, map_smul, map_zero, Nat.succ_add, hg] using h
  intro n w
  have h := congrArg (controlOp Q proj true) (hrel n)
  simp only [map_sum, map_smul, map_zero] at h
  simpa only [controlValue, g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h w

/-- The last `M` input symbols of a block of length at least `M`. -/
def markovTail {n : ℕ} (hn : M ≤ n) (x : Fin n → Fin kX) : Fin M → Fin kX :=
  fun j => x ⟨n - M + j.val, by omega⟩

private def segment (v : ℕ → Fin kX) (t n : ℕ) : Fin n → Fin kX := fun i => v (t+i.val)

private def stepWeight (Q : MarkovInput kX M) (v : ℕ → Fin kX) (t : ℕ) : ℝ :=
  (Q.trans (segment v t M)).pmf (v (t+M))

private lemma advance_segment (v : ℕ → Fin kX) (t : ℕ) :
    advanceWindow (segment v t M) (v (t+M)) = segment v (t+1) M := by
  funext j
  unfold advanceWindow segment
  split <;> congr 1 <;> (try dsimp) <;> omega

private lemma pathProb_segment (Q : MarkovInput kX M) (v : ℕ → Fin kX) (t n : ℕ) :
    pathProb Q (segment v t M) (segment v (t+M) n) =
      ∏ i : Fin n, stepWeight Q v (t+i.val) := by
  induction n generalizing t with
  | zero => simp [pathProb]
  | succ n ih =>
    have htail : Fin.tail (segment v (t+M) (n+1)) = segment v ((t+1)+M) n := by
      funext i
      change v ((t+M)+(i.val+1)) = v (((t+1)+M)+i.val)
      congr 1
      omega
    have hzero : segment v (t+M) (n+1) 0 = v (t+M) := by simp [segment]
    rw [pathProb, hzero, advance_segment, htail, ih, Fin.prod_univ_succ]
    simp [stepWeight, Nat.add_comm, Nat.add_left_comm]

private lemma markovBlockProb_segment (Q : MarkovInput kX M) (v : ℕ → Fin kX)
    {n : ℕ} (hn : M ≤ n) :
    markovBlockProb Q n hn (segment v 0 n) =
      Q.init.pmf (segment v 0 M) * ∏ i : Fin (n-M), stepWeight Q v i.val := by
  unfold markovBlockProb stepWeight segment
  simp

private lemma markovBlockProb_split_segment (Q : MarkovInput kX M) (v : ℕ → Fin kX)
    {n : ℕ} (hn : M ≤ n) (L : ℕ) :
    markovBlockProb Q (n+L) (by omega) (segment v 0 (n+L)) =
      markovBlockProb Q n hn (segment v 0 n) *
      pathProb Q (segment v (n-M) M) (segment v n L) := by
  have hp := pathProb_segment Q v (n-M) L
  rw [Nat.sub_add_cancel hn] at hp
  rw [hp, markovBlockProb_segment, markovBlockProb_segment, mul_assoc]
  have he : n + L - M = (n - M) + L := by omega
  rw [he, Fin.prod_univ_add]
  rfl

private lemma dist_has_point {α : Type*} [Fintype α] (P : ProbDist α) : ∃ a, P.pmf a ≠ 0 := by
  by_contra! h
  have hs := P.sum_one
  simp [h] at hs

private def markovFiller (Q : MarkovInput kX M) : Fin kX :=
  (dist_has_point (Q.trans (dist_has_point Q.init).choose)).choose

/-- Exact factorization of the catalogue's distribution into a full prefix
and future path from its last window. No stationarity or nonsingularity is needed. -/
theorem markovBlockProb_append (Q : MarkovInput kX M) {n L : ℕ} (hn : M ≤ n)
    (x : Fin n → Fin kX) (y : Fin L → Fin kX) :
    markovBlockProb Q (n+L) (by omega) (Fin.append x y) =
      markovBlockProb Q n hn x * pathProb Q (markovTail hn x) y := by
  let v (j : ℕ) := if h : j < n+L then Fin.append x y ⟨j,h⟩ else markovFiller Q
  have hv : segment v 0 (n+L) = Fin.append x y := by
    funext i
    simp [segment, v, i.isLt]
  have hx : segment v 0 n = x := by
    funext i
    have hi : i.val < n+L := by omega
    simp only [segment, v, Nat.zero_add, dite_eq_left hi]
    exact Fin.append_left x y i
  have hy : segment v n L = y := by
    funext i
    have hi : n+i.val < n+L := by omega
    simp only [segment, v, dite_eq_left hi]
    exact Fin.append_right x y i
  have hw : segment v (n-M) M = markovTail hn x := by
    funext i
    have hi : n-M+i.val < n := by omega
    have hij : n-M+i.val < n+L := by omega
    simpa [segment, v, markovTail, hij] using
      Fin.append_left x y (⟨n-M+i.val,hi⟩ : Fin n)
  simpa only [hv,hx,hy,hw] using markovBlockProb_split_segment Q v hn L

private lemma sum_word_append {α : Type*} [Fintype α] (n L : ℕ)
    (f : (Fin (n+L) → α) → ℝ) :
    ∑ z, f z = ∑ x : Fin n → α, ∑ y : Fin L → α, f (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv (α := α) n L) _ _ (fun _ => rfl)).symm

lemma markovBlockProb_nonneg (Q : MarkovInput kX M) {n : ℕ} (hn : M ≤ n)
    (x : Fin n → Fin kX) : 0 ≤ markovBlockProb Q n hn x :=
  mul_nonneg (Q.init.nonneg _) (Finset.prod_nonneg (fun _ _ => (Q.trans _).nonneg _))

lemma markovBlockProb_sum_one (Q : MarkovInput kX M) (n : ℕ) (hn : M ≤ n) :
    ∑ x : Fin n → Fin kX, markovBlockProb Q n hn x = 1 := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_word_append]
  simp_rw [markovBlockProb_append Q (le_refl M), ← Finset.mul_sum, pathProb_sum_one, mul_one]
  simpa [markovBlockProb] using Q.init.sum_one

/-- The catalogue's block mass, with normalization proved for its exact formula. -/
def markovDist (Q : MarkovInput kX M) (n : ℕ) (hn : M ≤ n) : ProbDist (Fin n → Fin kX) where
  pmf := markovBlockProb Q n hn
  nonneg := markovBlockProb_nonneg Q hn
  sum_one := markovBlockProb_sum_one Q n hn

/-- The projected block probability for the actual, arbitrarily initialized source. -/
def markovControlDist (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (n : ℕ) (hn : M ≤ n) : ProbDist (Fin n → Bool) :=
  (markovDist Q n hn).map (fun x i => proj (x i))

private lemma projectAppend_eq {n L : ℕ} (proj : Fin kX → Bool) (x : Fin n → Fin kX)
    (y : Fin L → Fin kX) (a : Fin n → Bool) (b : Fin L → Bool) :
    (fun i => proj (Fin.append x y i)) = Fin.append a b ↔
      (fun i => proj (x i)) = a ∧ (fun i => proj (y i)) = b := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd L i),
      funext fun j => by simpa using congrFun h (Fin.natAdd n j)⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i

private def prefixWeight (Q : MarkovInput kX M) (proj : Fin kX → Bool) {n : ℕ}
    (hn : M ≤ n) (a : Fin n → Bool) (x : Fin n → Fin kX) : ℝ :=
  if (fun i => proj (x i)) = a then markovBlockProb Q n hn x else 0

private lemma markovControlDist_pmf (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) :
    (markovControlDist Q proj n hn).pmf a = ∑ x, prefixWeight Q proj hn a x := by
  classical
  unfold markovControlDist markovDist ProbDist.map prefixWeight
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> rfl

private def windowWeight (Q : MarkovInput kX M) (proj : Fin kX → Bool) {n : ℕ}
    (hn : M ≤ n) (a : Fin n → Bool) (w : Fin M → Fin kX) : ℝ :=
  ∑ x : Fin n → Fin kX, if markovTail hn x = w then prefixWeight Q proj hn a x else 0

private lemma windowWeight_nonneg (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) (w : Fin M → Fin kX) :
    0 ≤ windowWeight Q proj hn a w := by
  apply Finset.sum_nonneg
  intro x _
  unfold prefixWeight
  split_ifs <;> simp_all [markovBlockProb_nonneg]

private lemma sum_windowWeight (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) (f : (Fin M → Fin kX) → ℝ) :
    ∑ w, windowWeight Q proj hn a w * f w =
      ∑ x, prefixWeight Q proj hn a x * f (markovTail hn x) := by
  classical
  simp_rw [windowWeight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private lemma sum_windowWeight_eq (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) :
    ∑ w, windowWeight Q proj hn a w = (markovControlDist Q proj n hn).pmf a := by
  rw [markovControlDist_pmf]
  simpa using sum_windowWeight Q proj hn a (fun _ => 1)

private lemma markovControlDist_append (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n L : ℕ} (hn : M ≤ n) (a : Fin n → Bool) (b : Fin L → Bool) :
    (markovControlDist Q proj (n+L) (by omega)).pmf (Fin.append a b) =
      ∑ w, windowWeight Q proj hn a w * controlValue Q proj (List.ofFn b) w := by
  classical
  rw [sum_windowWeight, markovControlDist_pmf, sum_word_append]
  apply Finset.sum_congr rfl
  intro x _
  rw [controlValue_ofFn_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  unfold prefixWeight
  simp only [projectAppend_eq, markovBlockProb_append Q hn x y]
  split_ifs <;> simp_all

/-- Every projected past has a single posterior over the finite input windows,
valid for all future lengths. A zero-probability past may use any posterior. -/
theorem exists_window_posterior (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) :
    ∃ row : ProbDist (Fin M → Fin kX), ∀ (L : ℕ) (b : Fin L → Bool),
      (markovControlDist Q proj (n+L) (by omega)).pmf (Fin.append a b) =
      (markovControlDist Q proj n hn).pmf a *
        ∑ w, row.pmf w * controlValue Q proj (List.ofFn b) w := by
  classical
  let s := (markovControlDist Q proj n hn).pmf a
  let p := windowWeight Q proj hn a
  have hsum : ∑ w, p w = s := sum_windowWeight_eq Q proj hn a
  have hp w : 0 ≤ p w := windowWeight_nonneg Q proj hn a w
  by_cases hs : s = 0
  · have hz w : p w = 0 := by
      have hle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin M → Fin kX))) => hp j)
        (Finset.mem_univ w)
      exact le_antisymm (by simpa [hsum, hs] using hle) (hp w)
    refine ⟨Q.init, fun L b => ?_⟩
    rw [markovControlDist_append]
    change (∑ w, p w * _) = s * _
    simp [hz, hs]
  · let row : ProbDist (Fin M → Fin kX) :=
      { pmf := fun w => p w / s
        nonneg := fun w => div_nonneg (hp w) ((markovControlDist Q proj n hn).nonneg a)
        sum_one := by rw [← Finset.sum_div, hsum, div_self hs] }
    refine ⟨row, fun L b => ?_⟩
    rw [markovControlDist_append, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change p w * _ = s * (p w / s * _)
    field_simp [hs]

end

end InfoTheory.Solutions.FSC
