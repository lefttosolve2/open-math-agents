import OMAStatements.S_mo_238448
import Mathlib

open OMA.S_mo_238448

/- TRUE. The labels in parts 0, 1, 2 make the Bool pair inr (v, i, true), inr (v, i, false) a
triangle-like gadget: both clash with each other, with inl (v, i) (part 1) and with inl (v, i+1)
(part 0), so with three colours inl (v, i) and inl (v, i+1) get the same colour. Hence a hyper
colouring is constant on each chain v, and part 2 makes the chains of s i and t i differ: a graph
colouring. Conversely colour the chain of v by c v and the gadget by c v + 1, c v + 2. Parts from 3
on carry the edge itself, which gives injectivity together with parts 0 and 1. -/

lemma hv_c0 {n m k : ℕ} (s t : Fin m → Fin n) (e : Edge n m) (j : Fin k) (h : j.val = 0) :
    coord s t e j = .inl (first e) := by simp [coord, h]

lemma hv_c1 {n m k : ℕ} (s t : Fin m → Fin n) (e : Edge n m) (j : Fin k) (h : j.val = 1) :
    coord s t e j = .inl (second e) := by simp [coord, h]

lemma hv_c2 {n m k : ℕ} (s t : Fin m → Fin n) (e : Edge n m) (j : Fin k) (h : j.val = 2) :
    coord s t e j = .inr (third s t e) := by simp [coord, h]

lemma hv_c3 {n m k : ℕ} (s t : Fin m → Fin n) (e : Edge n m) (j : Fin k) (h : 3 ≤ j.val) :
    coord s t e j = .inr (.inr e) := by
  unfold coord
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma hv_third_inr {n m : ℕ} (s t : Fin m → Fin n) (e : Edge n m) (x : Edge n m)
    (h : third s t e = .inr x) : x = e := by
  rcases e with ⟨v, i⟩ | ⟨v, i, b⟩
  · simp only [third] at h
    split_ifs at h <;> simp_all
  · unfold third at h
    simp_all

lemma hv_third_inl {n m : ℕ} (s t : Fin m → Fin n) (e : Edge n m) (j : Fin m)
    (h : third s t e = .inl j) : ∃ v i, e = .inl (v, i) ∧ i.val = j.val ∧ (v = s j ∨ v = t j) := by
  rcases e with ⟨v, i⟩ | ⟨v, i, b⟩
  · simp only [third] at h
    split_ifs at h with h1 h2
    · simp only [Sum.inl.injEq] at h
      subst h
      exact ⟨v, i, rfl, rfl, h2⟩
  · unfold third at h
    simp at h

lemma hv_conf {n m k : ℕ} (s t : Fin m → Fin n) (e f : Edge n m) (j : Fin k)
    (hj : coord s t e j = coord s t f j) :
    first e = first f ∨ second e = second f ∨ third s t e = third s t f ∨ e = f := by
  rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ 3 ≤ j.val by omega) with h | h | h | h
  · rw [hv_c0 s t e j h, hv_c0 s t f j h] at hj; exact Or.inl (Sum.inl_injective hj)
  · rw [hv_c1 s t e j h, hv_c1 s t f j h] at hj; exact Or.inr (Or.inl (Sum.inl_injective hj))
  · rw [hv_c2 s t e j h, hv_c2 s t f j h] at hj
    exact Or.inr (Or.inr (Or.inl (Sum.inr_injective hj)))
  · rw [hv_c3 s t e j h, hv_c3 s t f j h] at hj
    exact Or.inr (Or.inr (Or.inr (Sum.inr_injective (Sum.inr_injective hj))))

lemma hv_fin3 : ∀ a b x y : Fin 3, x ≠ y → a ≠ x → a ≠ y → b ≠ x → b ≠ y → a = b := by decide

lemma hv_fin3b : ∀ x : Fin 3, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x + 1 ≠ x + 2 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_238448.main := by
  intro n m k hk s t hst
  have j0 : (⟨0, by omega⟩ : Fin k).val = 0 := rfl
  have j1 : (⟨1, by omega⟩ : Fin k).val = 1 := rfl
  have j2 : (⟨2, by omega⟩ : Fin k).val = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- injectivity
    intro e f h
    have h0 := congrFun h ⟨0, by omega⟩
    have h1 := congrFun h ⟨1, by omega⟩
    have h2 := congrFun h ⟨2, by omega⟩
    simp only at h0 h1 h2
    rw [hv_c0 s t e _ j0, hv_c0 s t f _ j0] at h0
    rw [hv_c1 s t e _ j1, hv_c1 s t f _ j1] at h1
    rw [hv_c2 s t e _ j2, hv_c2 s t f _ j2] at h2
    have h0' := Sum.inl_injective h0
    have h1' := Sum.inl_injective h1
    have h2' := Sum.inr_injective h2
    rcases e with ⟨v, i⟩ | ⟨v, i, b⟩ <;> rcases f with ⟨w, i'⟩ | ⟨w, i', b'⟩
    · simp only [first, Prod.mk.injEq] at h0'
      rw [h0'.1, Fin.ext h0'.2]
    · simp only [first, second, Prod.mk.injEq] at h0' h1'
      omega
    · simp only [first, second, Prod.mk.injEq] at h0' h1'
      omega
    · have := hv_third_inr s t _ _ (show third s t (.inr (w, i', b')) = .inr (.inr (v, i, b)) from
        by rw [← h2']; rfl)
      exact this
  · simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  · constructor
    · rintro ⟨c, hc⟩
      let C : Edge n m → Fin 3 := Sum.elim (fun p => c p.1)
        (fun p => if p.2.2 then c p.1 + 1 else c p.1 + 2)
      refine ⟨C, fun e f hne ⟨j, hj⟩ => ?_⟩
      rcases hv_conf s t e f j hj with h | h | h | h
      · rcases e with ⟨v, i⟩ | ⟨v, i, b⟩ <;> rcases f with ⟨w, i'⟩ | ⟨w, i', b'⟩
        · simp only [first, Prod.mk.injEq] at h
          exact absurd (by rw [h.1, Fin.ext h.2]) hne
        · simp only [first, Prod.mk.injEq] at h
          simp only [C, Sum.elim_inl, Sum.elim_inr, h.1]
          have := hv_fin3b (c w)
          split_ifs <;> tauto
        · simp only [first, Prod.mk.injEq] at h
          simp only [C, Sum.elim_inl, Sum.elim_inr, h.1]
          have := hv_fin3b (c w)
          split_ifs <;> tauto
        · simp only [first, Prod.mk.injEq] at h
          have hi : i = i' := Fin.ext (by omega)
          have hb : b ≠ b' := by intro hb; exact hne (by rw [h.1, hi, hb])
          simp only [C, Sum.elim_inr, h.1]
          have := hv_fin3b (c w)
          cases b <;> cases b' <;> simp_all
      · rcases e with ⟨v, i⟩ | ⟨v, i, b⟩ <;> rcases f with ⟨w, i'⟩ | ⟨w, i', b'⟩
        · simp only [second, Prod.mk.injEq] at h
          exact absurd (by rw [h.1, Fin.ext h.2]) hne
        · simp only [second, Prod.mk.injEq] at h
          simp only [C, Sum.elim_inl, Sum.elim_inr, h.1]
          have := hv_fin3b (c w)
          split_ifs <;> tauto
        · simp only [second, Prod.mk.injEq] at h
          simp only [C, Sum.elim_inl, Sum.elim_inr, h.1]
          have := hv_fin3b (c w)
          split_ifs <;> tauto
        · simp only [second, Prod.mk.injEq] at h
          have hi : i = i' := Fin.ext h.2
          have hb : b ≠ b' := by intro hb; exact hne (by rw [h.1, hi, hb])
          simp only [C, Sum.elim_inr, h.1]
          have := hv_fin3b (c w)
          cases b <;> cases b' <;> simp_all
      · rcases hthe : third s t e with j' | x
        · rw [hthe] at h
          obtain ⟨v, i, rfl, hi, hv⟩ := hv_third_inl s t _ j' hthe
          obtain ⟨w, i', rfl, hi', hw⟩ := hv_third_inl s t _ j' h.symm
          have hii : i = i' := Fin.ext (by omega)
          have hvw : v ≠ w := by intro hvw; exact hne (by rw [hvw, hii])
          simp only [C, Sum.elim_inl]
          have := hc j'
          rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
          · exact absurd rfl hvw
          · exact this
          · exact fun h' => this h'.symm
          · exact absurd rfl hvw
        · rw [hthe] at h
          have e1 := hv_third_inr s t e x hthe
          have e2 := hv_third_inr s t f x h.symm
          exact absurd (e1.symm.trans e2) hne
      · exact absurd h hne
    · rintro ⟨C, hC⟩
      have hchain : ∀ v : Fin n, ∀ i : ℕ, ∀ hi : i < m + 1,
          C (.inl (v, ⟨i, hi⟩)) = C (.inl (v, ⟨0, by omega⟩)) := by
        intro v i
        induction i with
        | zero => intro hi; rfl
        | succ i ih =>
          intro hi
          rw [← ih (by omega)]
          have hTF : C (.inr (v, ⟨i, by omega⟩, true)) ≠ C (.inr (v, ⟨i, by omega⟩, false)) :=
            hC _ _ (by simp) ⟨⟨0, by omega⟩, by rw [hv_c0 s t _ _ j0, hv_c0 s t _ _ j0]; rfl⟩
          have hA : ∀ b : Bool, C (.inl (v, ⟨i, by omega⟩)) ≠ C (.inr (v, ⟨i, by omega⟩, b)) := by
            intro b
            exact hC _ _ (by simp) ⟨⟨1, by omega⟩, by rw [hv_c1 s t _ _ j1, hv_c1 s t _ _ j1]; rfl⟩
          have hB : ∀ b : Bool, C (.inl (v, ⟨i + 1, hi⟩)) ≠ C (.inr (v, ⟨i, by omega⟩, b)) := by
            intro b
            exact hC _ _ (by simp) ⟨⟨0, by omega⟩, by rw [hv_c0 s t _ _ j0, hv_c0 s t _ _ j0]; rfl⟩
          exact hv_fin3 _ _ _ _ hTF (hB true) (hB false) (hA true) (hA false)
      refine ⟨fun v => C (.inl (v, ⟨0, by omega⟩)), fun i => ?_⟩
      have e1 := hchain (s i) i.val (by omega)
      have e2 := hchain (t i) i.val (by omega)
      simp only
      rw [← e1, ← e2]
      apply hC
      · intro h
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        exact hst i h.1
      · refine ⟨⟨2, by omega⟩, ?_⟩
        rw [hv_c2 s t _ _ j2, hv_c2 s t _ _ j2]
        have hi : i.val < m := i.isLt
        simp [third, hi]
