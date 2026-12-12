import OMAStatements.S_mo_423423
import Mathlib

/-!
Everything is a coefficientwise computation. The only non-definitional point is the
linearity `Φ(a b) = a · Φ(b)`, which amounts to splitting off the last term of the Cauchy
product `∑_{i ≤ n+1} P_i Q_{n+1-i} = Q_0 P_{n+1} + ∑_{i ≤ n} P_i Q_{n-i+1}`; this is proved
by induction on the concrete sum `sumFin`.
-/

open OMA.S_mo_423423 in
theorem OMA.solution : type_of% @OMA.S_mo_423423.main := by
  have hz : ∀ (n : Nat) (f : Fin n → Int), (∀ i, f i = 0) → sumFin n f = 0 := by
    intro n
    induction n with
    | zero => intro f _; rfl
    | succ n ih =>
      intro f h
      show f 0 + sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = 0
      rw [h, ih _ (fun i => h _), Int.add_zero]
  have hlast : ∀ (n : Nat) (f : Fin (n + 1) → Int), sumFin (n + 1) f =
      sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
    intro n
    induction n with
    | zero =>
      intro f
      show f ⟨0, Nat.lt_succ_self 0⟩ + 0 = 0 + f ⟨0, Nat.lt_succ_self 0⟩
      rw [Int.add_zero, Int.zero_add]
    | succ n ih =>
      intro f
      show f 0 + sumFin (n + 1) (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = _
      rw [ih]
      exact (Int.add_assoc _ _ _).symm
  have hcongr : ∀ (n : Nat) (f g : Fin n → Int), (∀ i, f i = g i) → sumFin n f = sumFin n g := by
    intro n f g h
    rw [show f = g from funext h]
  have hneg : ∀ (n : Nat) (f : Fin n → Int), sumFin n (fun i => -f i) = -sumFin n f := by
    intro n
    induction n with
    | zero =>
      intro f
      show (0 : Int) = -0
      exact Int.neg_zero.symm
    | succ n ih =>
      intro f
      show -f 0 + sumFin n (fun i => -f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        -(f 0 + sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      rw [ih, Int.neg_add]
  have L : ∀ (P Q : Nat → Int) (n : Nat),
      sumFin (n + 2) (fun i => P i.val * Q (n + 1 - i.val)) =
        Q 0 * P (n + 1) + sumFin (n + 1) (fun i => P i.val * Q (n - i.val + 1)) := by
    intro P Q n
    have h0 := hlast (n + 1) (fun i => P i.val * Q (n + 1 - i.val))
    have h1 : sumFin (n + 1) (fun i : Fin (n + 1) => P i.val * Q (n + 1 - i.val)) =
        sumFin (n + 1) (fun i => P i.val * Q (n - i.val + 1)) :=
      hcongr _ _ _ (fun i => congrArg (fun t => P i.val * Q t) (by omega))
    have h2 : P (n + 1) * Q (n + 1 - (n + 1)) = Q 0 * P (n + 1) := by
      rw [Nat.sub_self, Int.mul_comm]
    calc sumFin (n + 2) (fun i => P i.val * Q (n + 1 - i.val))
        = sumFin (n + 1) (fun i : Fin (n + 1) => P i.val * Q (n + 1 - i.val)) +
            P (n + 1) * Q (n + 1 - (n + 1)) := h0
      _ = sumFin (n + 1) (fun i => P i.val * Q (n - i.val + 1)) + Q 0 * P (n + 1) := by
          rw [h1, h2]
      _ = _ := Int.add_comm _ _
  have hext : ∀ (ω η : RosenlichtForm), ω.res1 = η.res1 → ω.reg1 = η.reg1 →
      ω.res2 = η.res2 → ω.reg2 = η.reg2 → ω = η := by
    intro ω η h1 h2 h3 h4
    cases ω
    cases η
    simp only [RosenlichtForm.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩
  have hextN : ∀ (a b : NodalRing), a.p = b.p → a.q = b.q → a = b := by
    intro a b h1 h2
    cases a
    cases b
    simp only [NodalRing.mk.injEq]
    exact ⟨h1, h2⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨rfl, rfl, fun _ => rfl, fun _ => Int.neg_zero⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro n
    exact hz _ _ (fun i => Int.mul_zero _)
  · intro n
    exact hz _ _ (fun i => Int.zero_mul _)
  · intro x y
    refine ⟨?_, ?_⟩
    · show (1 : Int) * x - 0 * y = x
      omega
    · show (0 : Int) * x - 1 * y = -y
      omega
  · intro a b
    refine ⟨?_, ?_⟩
    · refine hext _ _ rfl rfl ?_ ?_
      · show -(a.q 0 + b.q 0) = -a.q 0 + -b.q 0
        omega
      · funext n
        show -(a.q (n + 1) + b.q (n + 1)) = -a.q (n + 1) + -b.q (n + 1)
        omega
    · refine hext _ _ ?_ ?_ ?_ ?_
      · show a.p 0 * b.p 0 + 0 = a.p 0 * b.p 0
        exact Int.add_zero _
      · funext n
        show sumFin (n + 2) (fun i => a.p i.val * b.p (n + 1 - i.val)) =
          b.p 0 * a.p (n + 1) + sumFin (n + 1) (fun i => a.p i.val * b.p (n - i.val + 1))
        exact L a.p b.p n
      · show -(a.q 0 * b.q 0 + 0) = a.q 0 * -b.q 0
        rw [Int.add_zero, Int.mul_neg]
      · funext n
        show -(sumFin (n + 2) (fun i => a.q i.val * b.q (n + 1 - i.val))) =
          (-b.q 0) * a.q (n + 1) +
            sumFin (n + 1) (fun i => a.q i.val * (-(b.q (n - i.val + 1))))
        rw [L, hcongr (n + 1) (fun i => a.q i.val * (-(b.q (n - i.val + 1))))
          (fun i => -(a.q i.val * b.q (n - i.val + 1))) (fun i => Int.mul_neg _ _),
          hneg, Int.neg_add, Int.neg_mul]
  · intro a
    refine hextN _ _ ?_ ?_
    · funext n
      cases n with
      | zero => rfl
      | succ m => rfl
    · funext n
      cases n with
      | zero =>
        show - -a.q 0 = a.q 0
        exact Int.neg_neg _
      | succ m =>
        show - -a.q (m + 1) = a.q (m + 1)
        exact Int.neg_neg _
  · intro ω
    refine hext _ _ rfl rfl ?_ ?_
    · show - -ω.res2 = ω.res2
      exact Int.neg_neg _
    · funext n
      show - -ω.reg2 n = ω.reg2 n
      exact Int.neg_neg _
  · intro α1 β1 α2 β2 h
    exact ⟨congrArg RosenlichtForm.reg1 h, congrArg RosenlichtForm.reg2 h⟩
  · intro ω
    constructor
    · intro h
      refine ⟨ω.reg1, ω.reg2, hext _ _ h rfl ?_ rfl⟩
      show ω.res2 = 0
      have h1 := ω.res_sum
      omega
    · rintro ⟨α, β, h⟩
      subst h
      rfl
  · intro r
    exact ⟨⟨r, fun _ => 0, -r, fun _ => 0, by omega⟩, rfl⟩
  · intro a
    constructor
    · intro h
      refine ⟨Series.shift a.p, Series.neg (Series.shift a.q), hext _ _ h rfl ?_ rfl⟩
      show -a.q 0 = 0
      have h1 := a.glue
      omega
    · rintro ⟨α, β, h⟩
      exact congrArg RosenlichtForm.res1 h
