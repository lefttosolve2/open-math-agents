import OMAStatements.S_mo_471241
import Mathlib

/-!
Part 1: the induced maps on quotients are computed on representatives; the
kernel statements use `act g (x - y) = act g x - act g y`; for injectivity of
`ρ_N` we show that `g₂⁻¹ g₁` lies in every kernel (equality in the quotient
gives membership of the difference because congruence modulo an ideal is an
equivalence relation), hence acts trivially.
Part 2: componentwise identities.  Part 3: peel off the filtration one step at
a time, concatenating the spanning lists.  Part 4: a degree larger than all
the degree bounds gives coefficient `0` for every combination.
-/

open OMA.S_mo_471241 in
theorem OMA.solution : type_of% @OMA.S_mo_471241.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G A _ _ α F
    have hsub : ∀ (g : G) (x y : A), α.act g (x - y) = α.act g x - α.act g y := by
      intro g x y
      rw [sub_eq_add_neg, sub_eq_add_neg, α.act_add, α.act_neg]
    have hexact : ∀ (n : Nat) (x y : A),
        toQuot (F.ideal n) x = toQuot (F.ideal n) y → (F.ideal n).mem (x - y) := by
      intro n x y h
      have h' := Quot.eqvGen_exact h
      clear h
      induction h' with
      | rel x y hr => exact hr
      | refl x =>
        rw [sub_self]
        exact (F.ideal n).zero_mem
      | symm x y _ ih =>
        have e : y - x = -(x - y) := by ring
        rw [e]
        exact (F.ideal n).neg_mem ih
      | trans x y z _ _ ih1 ih2 =>
        have e : x - z = (x - y) + (y - z) := by ring
        rw [e]
        exact (F.ideal n).add_mem ih1 ih2
    have down : ∀ (g : G) (k m : Nat), infKer F (m + k) g → infKer F m g := by
      intro g k
      induction k with
      | zero =>
        intro m h
        exact h
      | succ k ih =>
        intro m h
        exact ih m (fun a => F.antitone (m + k) _ (h a))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n q
      refine Quot.inductionOn q ?_
      intro a
      exact congrArg (toQuot (F.ideal n)) (α.act_one a)
    · intro n g h q
      refine Quot.inductionOn q ?_
      intro a
      exact congrArg (toQuot (F.ideal n)) (α.act_mul g h a)
    · intro n g h a
      exact F.antitone n _ (h a)
    · intro n a
      rw [α.act_one, sub_self]
      exact (F.ideal n).zero_mem
    · intro n g h hg hh a
      have e : α.act (g * h) a - a = α.act g (α.act h a - a) + (α.act g a - a) := by
        rw [α.act_mul, hsub]
        ring
      rw [e]
      exact (F.ideal n).add_mem (F.invariant n g _ (hh a)) (hg a)
    · intro n g hg a
      have e : α.act g⁻¹ a - a = -(α.act g⁻¹ (α.act g a - a)) := by
        rw [hsub, ← α.act_mul, inv_mul_cancel, α.act_one]
        ring
      rw [e]
      exact (F.ideal n).neg_mem (F.invariant n g⁻¹ _ (hg a))
    · intro n g h hh a
      have e1 : α.act g (α.act g⁻¹ a) = a := by
        rw [← α.act_mul, mul_inv_cancel, α.act_one]
      have e : α.act (g * h * g⁻¹) a - a =
          α.act g (α.act h (α.act g⁻¹ a) - α.act g⁻¹ a) := by
        rw [hsub, α.act_mul, α.act_mul, e1]
      rw [e]
      exact F.invariant n g _ (hh (α.act g⁻¹ a))
    · intro hK g
      constructor
      · intro h a
        exact sub_eq_zero.mp (hK _ (fun n => h n a))
      · intro h n a
        rw [h a, sub_self]
        exact (F.ideal n).zero_mem
    · intro hK hfaith N hstab g₁ g₂ hq
      have hN : infKer F N (g₂⁻¹ * g₁) := by
        intro a
        have h1 := hexact N _ _ (hq (toQuot (F.ideal N) a))
        have h2 := F.invariant N g₂⁻¹ _ h1
        have e : α.act (g₂⁻¹ * g₁) a - a = α.act g₂⁻¹ (α.act g₁ a - α.act g₂ a) := by
          rw [hsub, ← α.act_mul, ← α.act_mul, inv_mul_cancel, α.act_one]
        rw [e]
        exact h2
      have key : ∀ m, infKer F m (g₂⁻¹ * g₁) := by
        intro m
        rcases Nat.le_total N m with h | h
        · exact hstab m h _ hN
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
          rw [hk] at hN
          exact down _ k m hN
      have hfix : ∀ a : A, α.act (g₂⁻¹ * g₁) a = a :=
        fun a => sub_eq_zero.mp (hK _ (fun n => key n a))
      exact (inv_mul_eq_one.mp (hfaith _ hfix)).symm
  · intro k _
    refine ⟨fun z => Prod.ext rfl (neg_neg _), fun z w => Prod.ext rfl (neg_add _ _), ?_,
      Prod.ext rfl neg_zero, ?_⟩
    · intro z w
      refine Prod.ext ?_ ?_
      · show z.1 * w.1 - z.2 * w.2 = z.1 * w.1 - (-z.2) * (-w.2)
        ring
      · show -(z.1 * w.2 + z.2 * w.1) = z.1 * (-w.2) + (-z.2) * w.1
        ring
    · intro h2 h
      have h' : -(1 : k) = 1 := congrArg Prod.snd h
      apply h2
      linear_combination (-1 : k) * h'
  · intro k A _ smul n V B _ hzero hstep
    have lc_append : ∀ cs1 cs2 : List (k × A),
        linComb smul (cs1 ++ cs2) = linComb smul cs1 + linComb smul cs2 := by
      intro cs1 cs2
      induction cs1 with
      | nil =>
        show linComb smul cs2 = 0 + linComb smul cs2
        rw [zero_add]
      | cons p cs ih =>
        obtain ⟨c, v⟩ := p
        show smul c v + linComb smul (cs ++ cs2) = smul c v + linComb smul cs + linComb smul cs2
        rw [ih, add_assoc]
    have span_add : ∀ (L1 L2 : List A) (x y : A), inSpan smul L1 x → inSpan smul L2 y →
        inSpan smul (L1 ++ L2) (x + y) := by
      rintro L1 L2 x y ⟨cs1, h1, e1⟩ ⟨cs2, h2, e2⟩
      refine ⟨cs1 ++ cs2, fun p hp => ?_, by rw [lc_append, e1, e2]⟩
      rcases List.mem_append.mp hp with h | h
      · exact List.mem_append_left _ (h1 p h)
      · exact List.mem_append_right _ (h2 p h)
    have Q : ∀ m : Nat, ∃ L : List A,
        (∀ a, V 0 a → ∃ b, inSpan smul L b ∧ V m (a - b)) ∧
        L.length = (List.range m).foldl (fun acc j => acc + (B j).length) 0 := by
      intro m
      induction m with
      | zero =>
        exact ⟨[], fun a ha => ⟨0, ⟨([] : List (k × A)), fun p hp => absurd hp List.not_mem_nil, rfl⟩,
          by rw [sub_zero]; exact ha⟩, rfl⟩
      | succ m ih =>
        obtain ⟨L, hL, hlen⟩ := ih
        refine ⟨L ++ B m, fun a ha => ?_, ?_⟩
        · obtain ⟨b, hb, hV⟩ := hL a ha
          obtain ⟨b', hb', hV'⟩ := hstep m _ hV
          exact ⟨b + b', span_add _ _ _ _ hb hb', by rw [← sub_sub]; exact hV'⟩
        · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.length_append, hlen]
    obtain ⟨L, hL, hlen⟩ := Q n
    refine ⟨L, fun a ha => ?_, hlen⟩
    obtain ⟨b, hb, hV⟩ := hL a ha
    have e : a = b := sub_eq_zero.mp (hzero _ hV)
    rw [e]
    exact hb
  · intro G A _ _ α g a h
    have h' : a = 0 := h
    show α.act g a = 0
    rw [h', α.act_zero]
  · intro k _ h1 B
    have hD : ∀ B : List (BoundedPoly k), ∃ D : Nat, ∀ q ∈ B, q.deg < D := by
      intro B
      induction B with
      | nil => exact ⟨0, fun q hq => by cases hq⟩
      | cons q0 B ih =>
        obtain ⟨D, hD⟩ := ih
        refine ⟨max D (q0.deg + 1), fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | h
        · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        · exact lt_of_lt_of_le (hD q h) (le_max_left _ _)
    obtain ⟨D, hD⟩ := hD B
    have z : ∀ cs : List (k × (Nat → k)), (∀ p ∈ cs, ∃ q ∈ B, p.2 = q.coeff) →
        polyLinComb cs D = 0 := by
      intro cs
      induction cs with
      | nil =>
        intro _
        rfl
      | cons p cs ih =>
        intro h
        obtain ⟨c, f⟩ := p
        obtain ⟨q, hq, hf⟩ := h (c, f) (List.mem_cons.mpr (Or.inl rfl))
        have hf' : f = q.coeff := hf
        show c * f D + polyLinComb cs D = 0
        rw [ih (fun p hp => h p (List.mem_cons.mpr (Or.inr hp))), hf', q.vanish D (hD q hq),
          mul_zero, add_zero]
    refine ⟨D, fun cs h => ?_⟩
    rw [z cs h]
    show (0 : k) ≠ (if D = D then 1 else 0)
    rw [if_pos rfl]
    exact fun e => h1 e.symm
