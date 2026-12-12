import OMAStatements.S_mo_311181
import Mathlib

/-!
All quantities are double sums over the two pulse lists (plus a range sum).  After
proving linearity of `sumList` / `sumRange` and the exchange of the two, every identity
reduces to a pointwise identity between indicator functions: a window of length `Q`
is the difference of two half-lines, and `a + b < n Q` is decided by the quotients of
`a`, `b` and the carry of the remainders.  The window statement splits the range
`[0, Q)` into `[0, M)`, a middle part where the summand vanishes, and `[Q - M, Q)`.
The numerical part is evaluated by the kernel.
-/

open OMA.S_mo_311181 in
theorem OMA.solution : type_of% @OMA.S_mo_311181.main := by
  have hL_zero : ∀ {α : Type} (l : List α), sumList (fun _ : α => (0 : Int)) l = 0 := by
    intro α l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show (0 : Int) + sumList (fun _ : α => (0 : Int)) l = 0
      rw [ih, add_zero]
  have hL_add : ∀ {α : Type} (u v : α → Int) (l : List α),
      sumList (fun x => u x + v x) l = sumList u l + sumList v l := by
    intro α u v l
    induction l with
    | nil => exact (add_zero 0).symm
    | cons a l ih =>
      show (u a + v a) + sumList (fun x => u x + v x) l =
        (u a + sumList u l) + (v a + sumList v l)
      rw [ih]
      ring
  have hL_sub : ∀ {α : Type} (u v : α → Int) (l : List α),
      sumList u l - sumList v l = sumList (fun x => u x - v x) l := by
    intro α u v l
    induction l with
    | nil => exact sub_zero 0
    | cons a l ih =>
      show (u a + sumList u l) - (v a + sumList v l) =
        (u a - v a) + sumList (fun x => u x - v x) l
      rw [← ih]
      ring
  have hR_sub : ∀ (u v : Nat → Int) (m : Nat),
      sumRange m u - sumRange m v = sumRange m (fun r => u r - v r) := by
    intro u v m
    induction m with
    | zero => exact sub_zero 0
    | succ k ih =>
      show (sumRange k u + u k) - (sumRange k v + v k) =
        sumRange k (fun r => u r - v r) + (u k - v k)
      rw [← ih]
      ring
  have hR_zero : ∀ (m : Nat) (h : Nat → Int), (∀ r, r < m → h r = 0) → sumRange m h = 0 := by
    intro m h hz
    induction m with
    | zero => rfl
    | succ k ih =>
      show sumRange k h + h k = 0
      rw [ih (fun r hr => hz r (by omega)), hz k (by omega), add_zero]
  have hR_append : ∀ (a b : Nat) (h : Nat → Int),
      sumRange (a + b) h = sumRange a h + sumRange b (fun r => h (a + r)) := by
    intro a b h
    induction b with
    | zero => exact (add_zero _).symm
    | succ b ih =>
      show sumRange (a + b) h + h (a + b) =
        sumRange a h + (sumRange b (fun r => h (a + r)) + h (a + b))
      rw [ih]
      ring
  have hR_split : ∀ (Q M : Nat) (h : Nat → Int), 2 * M ≤ Q →
      (∀ r, M ≤ r → r < Q - M → h r = 0) →
      sumRange Q h = sumRange M h + sumRange M (fun r => h (Q - M + r)) := by
    intro Q M h hM hz
    have e := hR_append (M + (Q - 2 * M)) M h
    have hQM : M + (Q - 2 * M) = Q - M := by omega
    have hQ2 : Q - M + M = Q := by omega
    rw [hR_append M (Q - 2 * M) h,
      hR_zero (Q - 2 * M) (fun r => h (M + r)) (fun r hr => hz (M + r) (by omega) (by omega)),
      add_zero, hQM, hQ2] at e
    exact e
  have hR_list : ∀ {α : Type} (u : Nat → α → Int) (l : List α) (m : Nat),
      sumRange m (fun r => sumList (fun x => u r x) l) =
        sumList (fun x => sumRange m (fun r => u r x)) l := by
    intro α u l m
    induction m with
    | zero => exact (hL_zero l).symm
    | succ k ih =>
      exact (congrArg (· + sumList (fun x => u k x) l) ih).trans
        (hL_add (fun x => sumRange k (fun r => u r x)) (fun x => u k x) l).symm
  have hR_ind : ∀ (Q : Nat) (c m w : Int),
      sumRange Q (fun r => if c = m + (r : Int) then w else 0) =
        if m ≤ c ∧ c < m + (Q : Int) then w else 0 := by
    intro Q c m w
    induction Q with
    | zero =>
      show (0 : Int) = if m ≤ c ∧ c < m + ((0 : Nat) : Int) then w else 0
      rw [if_neg (by omega)]
    | succ k ih =>
      show sumRange k (fun r => if c = m + (r : Int) then w else 0) +
          (if c = m + (k : Int) then w else 0) =
        if m ≤ c ∧ c < m + ((k + 1 : Nat) : Int) then w else 0
      rw [ih]
      split_ifs <;> omega
  have hD_congr : ∀ (φ ψ : Int × Int → Int × Int → Int) (f g : Sparse),
      (∀ p q, φ p q = ψ p q) →
      sumList (fun p => sumList (fun q => φ p q) g) f =
        sumList (fun p => sumList (fun q => ψ p q) g) f := by
    intro φ ψ f g h
    have e : φ = ψ := funext fun p => funext fun q => h p q
    rw [e]
  have hD_sub : ∀ (φ ψ : Int × Int → Int × Int → Int) (f g : Sparse),
      sumList (fun p => sumList (fun q => φ p q) g) f -
          sumList (fun p => sumList (fun q => ψ p q) g) f =
        sumList (fun p => sumList (fun q => φ p q - ψ p q) g) f := by
    intro φ ψ f g
    exact (hL_sub (fun p => sumList (fun q => φ p q) g) (fun p => sumList (fun q => ψ p q) g)
      f).trans (congrArg (fun F => sumList F f)
        (funext fun p => hL_sub (fun q => φ p q) (fun q => ψ p q) g))
  have hR_D : ∀ (m : Nat) (φ : Nat → Int × Int → Int × Int → Int) (f g : Sparse),
      sumRange m (fun r => sumList (fun p => sumList (fun q => φ r p q) g) f) =
        sumList (fun p => sumList (fun q => sumRange m (fun r => φ r p q)) g) f := by
    intro m φ f g
    exact (hR_list (fun r p => sumList (fun q => φ r p q) g) f m).trans
      (congrArg (fun F => sumList F f) (funext fun p => hR_list (fun r q => φ r p q) g m))
  have step : ∀ (f g : Sparse) (Q : Nat) (n : Int), blockSum f g Q n =
      sumList (fun p => sumList (fun q =>
        (if n * (Q : Int) ≤ p.1 + q.1 ∧ p.1 + q.1 < n * (Q : Int) + (Q : Int)
          then p.2 * q.2 else 0)) g) f := by
    intro f g Q n
    have a := hR_D Q
      (fun r p q => if p.1 + q.1 = n * (Q : Int) + (r : Int) then p.2 * q.2 else 0) f g
    have b := hD_congr
      (fun p q => sumRange Q
        (fun r => if p.1 + q.1 = n * (Q : Int) + (r : Int) then p.2 * q.2 else 0))
      (fun p q => if n * (Q : Int) ≤ p.1 + q.1 ∧ p.1 + q.1 < n * (Q : Int) + (Q : Int)
        then p.2 * q.2 else 0) f g
      (fun p q => hR_ind Q (p.1 + q.1) (n * (Q : Int)) (p.2 * q.2))
    exact a.trans b
  have pw1 : ∀ (Q : Nat) (n c w : Int),
      ((if c < (n + 1) * (Q : Int) then w else 0) - (if c < n * (Q : Int) then w else 0)) =
        (if n * (Q : Int) ≤ c ∧ c < n * (Q : Int) + (Q : Int) then w else 0) := by
    intro Q n c w
    have hm : (n + 1) * (Q : Int) = n * (Q : Int) + (Q : Int) := by ring
    rw [hm]
    split_ifs <;> omega
  have pw3 : ∀ (k n w : Int),
      ((if k < n + 1 then w else 0) - (if k < n then w else 0)) = (if k = n then w else 0) := by
    intro k n w
    split_ifs <;> omega
  have pwc : ∀ (Q k s n c w : Int), 0 < Q → 0 ≤ s → s < 2 * Q → c = Q * k + s →
      (if c < n * Q then w else 0) =
        (if k < n then w else 0) -
          (if k = n - 1 then (if Q ≤ s then w else 0) else 0) := by
    intro Q k s n c w hQ hs0 hs2 hc
    rcases lt_trichotomy k (n - 1) with h | h | h
    · have h1 := mul_le_mul_of_nonneg_left (show k ≤ n - 2 by omega) hQ.le
      have hlt : c < n * Q := by nlinarith
      rw [if_pos hlt, if_pos (show k < n by omega), if_neg (show ¬ k = n - 1 by omega), sub_zero]
    · by_cases hs : Q ≤ s
      · have hlt : ¬ c < n * Q := by
          intro hlt
          rw [hc, h] at hlt
          nlinarith
        rw [if_neg hlt, if_pos (show k < n by omega), if_pos h, if_pos hs, sub_self]
      · have hlt : c < n * Q := by
          rw [hc, h]
          nlinarith
        rw [if_pos hlt, if_pos (show k < n by omega), if_pos h, if_neg hs, sub_zero]
    · have h1 := mul_le_mul_of_nonneg_left (show n ≤ k by omega) hQ.le
      have hlt : ¬ c < n * Q := by
        intro hlt
        nlinarith
      rw [if_neg hlt, if_neg (show ¬ k < n by omega), if_neg (show ¬ k = n - 1 by omega),
        sub_zero]
  have hem : ∀ (a Q : Int), 0 < Q →
      0 ≤ Int.emod a Q ∧ Int.emod a Q < Q ∧ a = Q * Int.ediv a Q + Int.emod a Q := by
    intro a Q hQ
    refine ⟨Int.emod_nonneg a hQ.ne', Int.emod_lt_of_pos a hQ, ?_⟩
    have h := Int.emod_add_mul_ediv a Q
    show a = Q * (a / Q) + a % Q
    linarith
  have P1 : ∀ (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int),
      stepConv c0 f g (Q : Int) (n + 1) - stepConv c0 f g (Q : Int) n = blockSum f g Q n := by
    intro c0 f g Q n
    have e1 : stepConv c0 f g (Q : Int) (n + 1) - stepConv c0 f g (Q : Int) n =
        sumList (fun p => sumList (fun q =>
          if p.1 + q.1 < (n + 1) * (Q : Int) then p.2 * q.2 else 0) g) f -
        sumList (fun p => sumList (fun q =>
          if p.1 + q.1 < n * (Q : Int) then p.2 * q.2 else 0) g) f := by
      unfold stepConv
      ring
    exact e1.trans ((hD_sub _ _ f g).trans
      ((hD_congr _ _ f g (fun p q => pw1 Q n (p.1 + q.1) (p.2 * q.2))).trans
        (step f g Q n).symm))
  have P3a : ∀ (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int), 0 < Q →
      stepConv c0 f g (Q : Int) n =
        quotientStepConv c0 f g (Q : Int) n - carryDefect f g (Q : Int) (n - 1) := by
    intro c0 f g Q n hQ
    have hQ' : (0 : Int) < (Q : Int) := by omega
    have A : sumList (fun p => sumList (fun q =>
          if p.1 + q.1 < n * (Q : Int) then p.2 * q.2 else 0) g) f =
        sumList (fun p => sumList (fun q =>
          if Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int) < n then p.2 * q.2 else 0) g) f -
        sumList (fun p => sumList (fun q =>
          if Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int) = n - 1 then
            (if (Q : Int) ≤ Int.emod p.1 (Q : Int) + Int.emod q.1 (Q : Int)
              then p.2 * q.2 else 0)
          else 0) g) f := by
      refine ((hD_congr _ _ f g (fun p q => ?_)).trans (hD_sub _ _ f g).symm)
      obtain ⟨a1, a2, a3⟩ := hem p.1 (Q : Int) hQ'
      obtain ⟨b1, b2, b3⟩ := hem q.1 (Q : Int) hQ'
      exact pwc (Q : Int) (Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int))
        (Int.emod p.1 (Q : Int) + Int.emod q.1 (Q : Int)) n (p.1 + q.1) (p.2 * q.2) hQ'
        (by omega) (by omega) (by rw [mul_add]; omega)
    unfold stepConv quotientStepConv carryDefect
    linarith [A]
  refine ⟨fun c0 f g Q n _ => P1 c0 f g Q n, ?_, ?_, ?_, ?_⟩
  · intro c0 f g Q l n0 _
    induction l with
    | zero =>
      show stepConv c0 f g (Q : Int) (n0 + ((0 : Nat) : Int)) = stepConv c0 f g (Q : Int) n0 + 0
      rw [Nat.cast_zero, add_zero, add_zero]
    | succ l ih =>
      show stepConv c0 f g (Q : Int) (n0 + ((l + 1 : Nat) : Int)) =
        stepConv c0 f g (Q : Int) n0 +
          (sumRange l (fun t => blockSum f g Q (n0 + (t : Int))) + blockSum f g Q (n0 + (l : Int)))
      have h := P1 c0 f g Q (n0 + (l : Int))
      rw [show n0 + ((l + 1 : Nat) : Int) = n0 + (l : Int) + 1 by push_cast; ring]
      linarith
  · intro c0 f g Q n hQ
    refine ⟨P3a c0 f g Q n hQ, ?_⟩
    have B : quotientStepConv 0 f g (Q : Int) (n + 1) - quotientStepConv 0 f g (Q : Int) n =
        quotientConv f g (Q : Int) n := by
      have e : quotientStepConv 0 f g (Q : Int) (n + 1) - quotientStepConv 0 f g (Q : Int) n =
          sumList (fun p => sumList (fun q =>
            if Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int) < n + 1
              then p.2 * q.2 else 0) g) f -
          sumList (fun p => sumList (fun q =>
            if Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int) < n then p.2 * q.2 else 0) g) f := by
        unfold quotientStepConv
        ring
      exact e.trans ((hD_sub _ _ f g).trans (hD_congr _ _ f g
        (fun p q => pw3 (Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int)) n (p.2 * q.2))))
    have p1 := P1 0 f g Q n
    have a1 := P3a 0 f g Q (n + 1) hQ
    have a0 := P3a 0 f g Q n hQ
    rw [add_sub_cancel_right] at a1
    linarith
  · intro f g Q M w n hM hw
    have E1 : blockSum f g Q n - weightedBlockSum f g Q w n =
        sumRange Q (fun r => (1 - w r) * convEval f g (n * (Q : Int) + (r : Int))) :=
      (hR_sub (fun r => convEval f g (n * (Q : Int) + (r : Int)))
        (fun r => w r * convEval f g (n * (Q : Int) + (r : Int))) Q).trans
        (congrArg (sumRange Q) (funext fun r => by
          show convEval f g (n * (Q : Int) + (r : Int)) -
              w r * convEval f g (n * (Q : Int) + (r : Int)) =
            (1 - w r) * convEval f g (n * (Q : Int) + (r : Int))
          ring))
    have first : blockSum f g Q n - weightedBlockSum f g Q w n = boundaryError f g Q M w n :=
      E1.trans (hR_split Q M (fun r => (1 - w r) * convEval f g (n * (Q : Int) + (r : Int))) hM
        (fun r h1 h2 => by
          show (1 - w r) * convEval f g (n * (Q : Int) + (r : Int)) = 0
          rw [hw r h1 h2, sub_self, zero_mul]))
    refine ⟨first, ?_⟩
    intro h1 h2
    have z1 := hR_zero M (fun r => (1 - w r) * convEval f g (n * (Q : Int) + (r : Int)))
      (fun r hr => by
        show (1 - w r) * convEval f g (n * (Q : Int) + (r : Int)) = 0
        rw [h1 r hr, mul_zero])
    have z2 := hR_zero M
      (fun r => (1 - w (Q - M + r)) * convEval f g (n * (Q : Int) + ((Q - M + r : Nat) : Int)))
      (fun r hr => by
        show (1 - w (Q - M + r)) * convEval f g (n * (Q : Int) + ((Q - M + r : Nat) : Int)) = 0
        rw [h2 r hr, mul_zero])
    have hb : boundaryError f g Q M w n = 0 := (congrArg₂ (· + ·) z1 z2).trans (add_zero 0)
    linarith
  · show stepConv 4 [(-3, 2), (7, -1), (16, 3)] [(5, 5), (12, -2)] 10 1 = 18 ∧
      stepConv 4 [(-3, 2), (7, -1), (16, 3)] [(5, 5), (12, -2)] 10 2 = 15 ∧
      blockSum [(-3, 2), (7, -1), (16, 3)] [(5, 5), (12, -2)] 10 1 = -3 ∧
      quotientConv [(-3, 2), (7, -1), (16, 3)] [(5, 5), (12, -2)] 10 1 = 17 ∧
      carryDefect [(-3, 2), (7, -1), (16, 3)] [(5, 5), (12, -2)] 10 0 = -5 ∧
      carryDefect [(-3, 2), (7, -1), (16, 3)] [(5, 5), (12, -2)] 10 1 = 15 ∧
      weightedBlockSum [(-3, 2), (7, -1), (16, 3)] [(5, 5), (12, -2)] 10
        (fun r => if r < 2 then 0 else if r < 8 then 1 else 0) 1 = -5 ∧
      boundaryError [(-3, 2), (7, -1), (16, 3)] [(5, 5), (12, -2)] 10 2
        (fun r => if r < 2 then 0 else if r < 8 then 1 else 0) 1 = 2
    decide +kernel
