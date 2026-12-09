import OMAStatements.S_mo_284006

namespace OMA.P_mo_284006
open OMA.S_mo_284006

private lemma fibTerm_inGen {A : Type*} (op : A → A → A) (j k : A) :
    ∀ n : Nat, InGen op j k (fibTerm op n j k)
  | 0 => InGen.genR
  | 1 => InGen.genR
  | 2 => InGen.genL
  | n + 3 => InGen.app (fibTerm_inGen op j k (n + 2)) (fibTerm_inGen op j k (n + 1))

private lemma fibTerm_even_odd_aux {A : Type*} (E : ElemAlg A) (j k : A) (hjk : E.crit j ≤ E.crit k) :
    ∀ n : Nat,
      E.crit (fibTerm E.op (2 * (n + 1)) j k) = E.crit j ∧
      E.crit (fibTerm E.op (2 * n + 1) j k) < E.crit (fibTerm E.op (2 * (n + 1) + 1) j k) ∧
      E.crit j ≤ E.crit (fibTerm E.op (2 * n + 1) j k)
  | 0 => ⟨rfl, E.crit_ge j k hjk, hjk⟩
  | n + 1 => by
    rcases fibTerm_even_odd_aux E j k hjk n with ⟨ih_even, ih_odd, ih_le⟩
    have h_odd_gt : E.crit j < E.crit (fibTerm E.op (2 * (n + 1) + 1) j k) := by omega
    have h_even_eq : fibTerm E.op (2 * (n + 2)) j k =
        E.op (fibTerm E.op (2 * (n + 1) + 1) j k) (fibTerm E.op (2 * (n + 1)) j k) := by
      rw [show 2 * (n + 2) = 2 * n + 1 + 3 by omega,
          show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega,
          show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      rfl
    have h_even_crit : E.crit (fibTerm E.op (2 * (n + 2)) j k) = E.crit j := by
      rw [h_even_eq, E.crit_lt _ _ (by rw [ih_even]; exact h_odd_gt), ih_even]
    have h_next_odd_eq : fibTerm E.op (2 * (n + 2) + 1) j k =
        E.op (fibTerm E.op (2 * (n + 2)) j k) (fibTerm E.op (2 * (n + 1) + 1) j k) := by
      rw [show 2 * (n + 2) + 1 = 2 * n + 2 + 3 by omega,
          show 2 * (n + 2) = 2 * n + 2 + 2 by omega,
          show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by omega]
      rfl
    have h_next_odd_gt : E.crit (fibTerm E.op (2 * (n + 1) + 1) j k) <
        E.crit (fibTerm E.op (2 * (n + 2) + 1) j k) := by
      rw [h_next_odd_eq]
      exact E.crit_ge _ _ (by rw [h_even_crit]; exact Nat.le_of_lt h_odd_gt)
    exact ⟨h_even_crit, h_next_odd_gt, Nat.le_of_lt h_odd_gt⟩

private lemma fibTerm_even_odd {A : Type*} (E : ElemAlg A) (j k : A) (hjk : E.crit j ≤ E.crit k)
    (n : Nat) :
    E.crit (fibTerm E.op (2 * (n + 1)) j k) = E.crit j ∧
    E.crit (fibTerm E.op (2 * n + 1) j k) < E.crit (fibTerm E.op (2 * (n + 1) + 1) j k) :=
  let h := fibTerm_even_odd_aux E j k hjk n
  ⟨h.1, h.2.1⟩

private lemma fibTerm_odd_strictMono {A : Type*} (E : ElemAlg A) (j k : A) (hjk : E.crit j ≤ E.crit k) :
    ∀ {a b : Nat}, a < b →
      E.crit (fibTerm E.op (2 * a + 1) j k) < E.crit (fibTerm E.op (2 * b + 1) j k)
  | a, b, hab => by
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep := (fibTerm_even_odd E j k hjk b).2
      by_cases h : a = b
      · subst h; exact hstep
      · exact Nat.lt_trans (ih (by omega)) hstep

private lemma fibTerm_odd_le {A : Type*} (E : ElemAlg A) (j k : A) (hjk : E.crit j ≤ E.crit k) :
    ∀ {a b : Nat}, a ≤ b →
      E.crit (fibTerm E.op (2 * a + 1) j k) ≤ E.crit (fibTerm E.op (2 * b + 1) j k)
  | a, b, hab => by
    by_cases h : a = b
    · subst h; exact Nat.le_refl _
    · exact Nat.le_of_lt (fibTerm_odd_strictMono E j k hjk (by omega))

private lemma ne_cong_of_crit_lt {A : Type*} (E : ElemAlg A) (γ : Nat) (a b : A)
    (ha : E.crit a < γ) (hneq : E.crit a ≠ E.crit b) : ¬ E.cong γ a b :=
  fun h => hneq (E.cong_crit γ a b ha h)

private lemma quotient_lb {A : Type*} (E : ElemAlg A) (j k : A) (hjk : E.crit j ≤ E.crit k) (n : Nat) :
    ∃ f : Fin (n + 1) → A,
      (∀ i, InGen E.op j k (f i)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → ¬ E.cong (E.crit (fibTerm E.op (2 * n + 1) j k)) (f i₁) (f i₂)) := by
  refine ⟨fun i => fibTerm E.op (2 * i.1 + 1) j k, fun i => fibTerm_inGen E.op j k _, ?_⟩
  intro i₁ i₂ hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · have hlt := fibTerm_odd_strictMono E j k hjk h
    have hγ := Nat.lt_of_lt_of_le hlt (fibTerm_odd_le E j k hjk (Nat.le_of_lt_succ i₂.isLt))
    exact ne_cong_of_crit_lt E _ _ _ hγ (Nat.ne_of_lt hlt)
  · have hlt := fibTerm_odd_strictMono E j k hjk h
    have hγ := Nat.lt_of_lt_of_le hlt (fibTerm_odd_le E j k hjk (Nat.le_of_lt_succ i₁.isLt))
    exact fun hc => ne_cong_of_crit_lt E _ _ _ hγ (Nat.ne_of_lt hlt) (E.cong_symm _ _ _ hc)

private lemma crit_set_lb {A : Type*} (E : ElemAlg A) (j k : A) (hjk : E.crit j ≤ E.crit k) (n : Nat) :
    ∃ g : Fin (n + 1) → Nat,
      Function.Injective g ∧
      (∀ i, ∃ l, InGen E.op j k l ∧ E.crit l = g i ∧ g i ≤ E.crit (fibTerm E.op (2 * n + 1) j k)) := by
  refine ⟨fun i => E.crit (fibTerm E.op (2 * i.1 + 1) j k), ?_, fun i =>
    ⟨fibTerm E.op (2 * i.1 + 1) j k, fibTerm_inGen E.op j k _, rfl,
      fibTerm_odd_le E j k hjk (by omega)⟩⟩
  intro i₁ i₂ heq; by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact Nat.ne_of_lt (fibTerm_odd_strictMono E j k hjk h) heq
  · exact Nat.ne_of_gt (fibTerm_odd_strictMono E j k hjk h) heq

private lemma strict_gap_lb {A : Type*} (E : ElemAlg A) (j k : A) (hjk_lt : E.crit j < E.crit k) (n : Nat) :
    ∃ f : Fin (n + 2) → A,
      (∀ i, InGen E.op j k (f i)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → ¬ E.cong (E.crit (fibTerm E.op (2 * n + 1) j k)) (f i₁) (f i₂)) := by
  let f : Fin (n + 2) → A := fun i => if i.1 = 0 then j else fibTerm E.op (2 * (i.1 - 1) + 1) j k
  refine ⟨f, fun i => ?_, fun i₁ i₂ hne => ?_⟩
  · dsimp [f]; split; exact InGen.genL; exact fibTerm_inGen E.op j k _
  · have hlt_ord : ∀ a b : Fin (n + 2), a.1 < b.1 →
        E.crit (f a) < E.crit (f b) ∧ E.crit (f a) < E.crit (fibTerm E.op (2 * n + 1) j k) := by
      intro a b hab
      dsimp [f]
      by_cases ha : a.1 = 0
      · have hb : b.1 ≠ 0 := by omega
        rw [if_pos ha, if_neg hb]
        exact ⟨Nat.lt_of_lt_of_le hjk_lt (fibTerm_odd_le E j k (Nat.le_of_lt hjk_lt) (Nat.zero_le _)),
               Nat.lt_of_lt_of_le hjk_lt (fibTerm_odd_le E j k (Nat.le_of_lt hjk_lt) (Nat.zero_le _))⟩
      · have hb : b.1 ≠ 0 := by omega
        rw [if_neg ha, if_neg hb]
        have h1 := fibTerm_odd_strictMono E j k (Nat.le_of_lt hjk_lt) (show a.1 - 1 < b.1 - 1 by omega)
        exact ⟨h1, Nat.lt_of_lt_of_le h1 (fibTerm_odd_le E j k (Nat.le_of_lt hjk_lt) (by omega))⟩
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · obtain ⟨h1, h2⟩ := hlt_ord i₁ i₂ h
      exact ne_cong_of_crit_lt E _ _ _ h2 (Nat.ne_of_lt h1)
    · obtain ⟨h1, h2⟩ := hlt_ord i₂ i₁ h
      exact fun hc => ne_cong_of_crit_lt E _ _ _ h2 (Nat.ne_of_lt h1) (E.cong_symm _ _ _ hc)

end OMA.P_mo_284006

open OMA.S_mo_284006 OMA.P_mo_284006 in
theorem OMA.solution : type_of% @OMA.S_mo_284006.main := fun E j k hjk =>
  ⟨fun n => (fibTerm_even_odd E j k hjk n).1,
   fun n => (fibTerm_even_odd E j k hjk n).2,
   quotient_lb E j k hjk,
   crit_set_lb E j k hjk,
   fun hlt => strict_gap_lb E j k hlt,
   ⟨fibTerm_inGen E.op j k 5,
    (fibTerm_even_odd E j k hjk 1).1,
    hjk,
    (fibTerm_even_odd E j k hjk 0).2,
    (fibTerm_even_odd E j k hjk 1).2⟩⟩
