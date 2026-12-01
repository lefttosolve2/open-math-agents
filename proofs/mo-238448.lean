import OMAStatements.S_mo_238448
import Mathlib

namespace OMA.MO238448P

open OMA.S_mo_238448

lemma fin3_a (x : Fin 3) : x ≠ x + 1 := by revert x; decide
lemma fin3_b (x : Fin 3) : x ≠ x + 2 := by revert x; decide
lemma fin3_c (x : Fin 3) : x + 2 ≠ x + 1 := by revert x; decide
lemma fin3_chain (a b0 b1 a' : Fin 3) (h1 : a ≠ b0) (h2 : a ≠ b1) (h3 : b0 ≠ b1)
    (h4 : a' ≠ b0) (h5 : a' ≠ b1) : a' = a := by
  have := a.isLt; have := b0.isLt; have := b1.isLt; have := a'.isLt
  rw [Ne, Fin.ext_iff] at h1 h2 h3 h4 h5
  ext; omega

theorem inj (n m k : ℕ) (hk : 3 ≤ k) (s t : Fin m → Fin n) :
    Function.Injective (fun e : Edge n m => fun j : Fin k => coord s t e j) := by
  intro e f hef
  have h0 := congrFun hef ⟨0, by omega⟩
  have h1 := congrFun hef ⟨1, by omega⟩
  have h2 := congrFun hef ⟨2, by omega⟩
  simp only [coord] at h0 h1 h2
  simp at h0 h1 h2
  rcases e with ⟨v, i⟩ | ⟨v, i, b⟩ <;> rcases f with ⟨v', i'⟩ | ⟨v', i', b'⟩
  · simp only [first, Prod.mk.injEq] at h0
    obtain ⟨rfl, h⟩ := h0
    rw [Fin.ext h]
  · simp only [first, second, Prod.mk.injEq] at h0 h1
    omega
  · simp only [first, second, Prod.mk.injEq] at h0 h1
    omega
  · simpa [third] using h2

theorem card (n m : ℕ) : Fintype.card (Edge n m) = n * (3 * m + 1) := by
  simp [Edge, Fintype.card_sum, Fintype.card_prod] <;> ring

lemma coord_cases {n m k : ℕ} (s t : Fin m → Fin n) (e f : Edge n m) (j : Fin k)
    (hne : e ≠ f) (h : coord s t e j = coord s t f j) :
    first e = first f ∨ second e = second f ∨ third s t e = third s t f := by
  unfold coord at h
  split_ifs at h with h0 h1 h2
  · left; exact Sum.inl.inj h
  · right; left; exact Sum.inl.inj h
  · right; right; exact Sum.inr.inj h
  · exact absurd (Sum.inr.inj (Sum.inr.inj h)) hne

def colE {n m : ℕ} (c : Fin n → Fin 3) : Edge n m → Fin 3
  | .inl (v, _) => c v
  | .inr (v, _, b) => c v + (if b then 2 else 1)

lemma colE_inr_ne {n m : ℕ} (c : Fin n → Fin 3) (v : Fin n) (i i' : Fin m) (b b' : Bool)
    (hb : b ≠ b') : colE (m := m) c (.inr (v, i, b)) ≠ colE c (.inr (v, i', b')) := by
  cases b <;> cases b' <;> simp_all [colE]

theorem fwd (n m k : ℕ) (s t : Fin m → Fin n) :
    GraphColour s t → @HyperColour n m k s t := by
  rintro ⟨c, hc⟩
  refine ⟨colE c, ?_⟩
  rintro e f hne ⟨j, hj⟩
  rcases coord_cases s t e f j hne hj with h | h | h <;>
    rcases e with ⟨v, i⟩ | ⟨v, i, b⟩ <;> rcases f with ⟨v', i'⟩ | ⟨v', i', b'⟩
  -- first
  · simp only [first, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact absurd (by rw [Fin.ext h]) hne
  · simp only [first, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases b' <;> simp [colE, fin3_a, fin3_b]
  · simp only [first, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases b <;> simp [colE, (fin3_a _).symm, (fin3_b _).symm]
  · simp only [first, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hi : i = i' := Fin.ext (by omega)
    subst hi
    exact colE_inr_ne c v i i b b' (fun hb => hne (by rw [hb]))
  -- second
  · simp only [second, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact absurd (by rw [Fin.ext h]) hne
  · simp only [second, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases b' <;> simp [colE, fin3_a, fin3_b]
  · simp only [second, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases b <;> simp [colE, (fin3_a _).symm, (fin3_b _).symm]
  · simp only [second, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hi : i = i' := Fin.ext h
    subst hi
    exact colE_inr_ne c v i i b b' (fun hb => hne (by rw [hb]))
  -- third
  · simp only [third] at h
    split_ifs at h with h1 h2 h3 h4 h3' h4'
    · simp only [Sum.inl.injEq, Fin.mk.injEq] at h
      have hi : i = i' := Fin.ext h
      subst hi
      simp only [colE]
      rcases h2 with rfl | rfl <;> rcases h4 with h4 | h4
      · exact absurd (by rw [h4]) hne
      · rw [h4]; exact hc _
      · rw [h4]; exact (hc _).symm
      · exact absurd (by rw [h4]) hne
    all_goals simp_all
  · simp [third] at h
    split_ifs at h <;> simp_all
  · simp [third] at h
    split_ifs at h <;> simp_all
  · simp [third] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact absurd rfl hne

theorem bwd (n m k : ℕ) (hk : 3 ≤ k) (s t : Fin m → Fin n) (hst : ∀ i, s i ≠ t i) :
    @HyperColour n m k s t → GraphColour s t := by
  rintro ⟨C, hC⟩
  have conf0 : ∀ e f : Edge n m, e ≠ f → first e = first f → C e ≠ C f := by
    intro e f hne h
    exact hC e f hne ⟨⟨0, by omega⟩, by simp [coord, h]⟩
  have conf1 : ∀ e f : Edge n m, e ≠ f → second e = second f → C e ≠ C f := by
    intro e f hne h
    exact hC e f hne ⟨⟨1, by omega⟩, by simp [coord, h]⟩
  have conf2 : ∀ e f : Edge n m, e ≠ f → third s t e = third s t f → C e ≠ C f := by
    intro e f hne h
    exact hC e f hne ⟨⟨2, by omega⟩, by simp [coord, h]⟩
  have step : ∀ v (i : Fin m), C (.inl (v, i.succ)) = C (.inl (v, i.castSucc)) := by
    intro v i
    apply fin3_chain (C (.inl (v, i.castSucc))) (C (.inr (v, i, false))) (C (.inr (v, i, true)))
    · exact conf1 _ _ (by simp) (by simp [second])
    · exact conf1 _ _ (by simp) (by simp [second])
    · exact conf1 _ _ (by simp) (by simp [second])
    · exact conf0 _ _ (by simp) (by simp [first])
    · exact conf0 _ _ (by simp) (by simp [first])
  have chain : ∀ v (j : ℕ) (hj : j < m + 1),
      C (.inl (v, ⟨j, hj⟩)) = C (.inl (v, ⟨0, Nat.succ_pos m⟩)) := by
    intro v j
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj
      have := step v ⟨j, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      rw [this, ih]
  refine ⟨fun v => C (.inl (v, ⟨0, Nat.succ_pos m⟩)), fun i => ?_⟩
  have h := conf2 (.inl (s i, ⟨i.val, by omega⟩)) (.inl (t i, ⟨i.val, by omega⟩))
    (by simp [hst i]) (by simp [third])
  rw [chain (s i) i.val (by omega), chain (t i) i.val (by omega)] at h
  exact h

theorem solved' : ∀ n m k : ℕ, 3 ≤ k → ∀ s t : Fin m → Fin n,
    (∀ i, s i ≠ t i) →
    Function.Injective (fun e : Edge n m => fun j : Fin k => coord s t e j) ∧
    Fintype.card (Edge n m) = n*(3*m+1) ∧
    (GraphColour s t ↔ @HyperColour n m k s t) := by
  intro n m k hk s t hst
  exact ⟨inj n m k hk s t, card n m, fwd n m k s t, bwd n m k hk s t hst⟩

end OMA.MO238448P

theorem OMA.solution : type_of% @OMA.S_mo_238448.main := OMA.MO238448P.solved'
