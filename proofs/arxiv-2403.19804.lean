import OMAStatements.S_arxiv_2403_19804

open OMA.S_arxiv_2403_19804

namespace OMA.X_arxiv_2403_19804

def Cond (η : ℕ) (l : List ℕ) : Prop :=
  ∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]

theorem cond_single (η a : ℕ) : Cond η [a] := by
  intro i h; simp at h

theorem cond_cons (η a b : ℕ) (l : List ℕ) :
    Cond η (a :: b :: l) ↔ (if η % 2 = 0 then b < a else b ≤ a) ∧ Cond (η + 1) (b :: l) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 (by simp)
      simp only [zero_add, List.getElem_cons_succ, List.getElem_cons_zero] at this
      by_cases he : η % 2 = 0
      · rw [if_pos he]; rw [if_pos (Nat.even_iff.mpr he)] at this; exact this
      · rw [if_neg he]; rw [if_neg (fun h' => he (Nat.even_iff.mp h'))] at this; exact this
    · intro i hi
      have := h (i + 1) (by simp at hi ⊢; omega)
      have e : i + 1 + η = i + (η + 1) := by omega
      rw [e] at this
      simpa using this
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero =>
      simp only [zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
      by_cases he : η % 2 = 0
      · rw [if_pos he] at h0; rw [if_pos (Nat.even_iff.mpr he)]; exact h0
      · rw [if_neg he] at h0; rw [if_neg (fun h' => he (Nat.even_iff.mp h'))]; exact h0
    | succ j =>
      have := h1 j (by simp at hi ⊢; omega)
      have e : j + 1 + η = j + (η + 1) := by omega
      rw [e]
      simpa using this

def P (ν μ L η h : ℕ) (l : List ℕ) : Prop :=
  1 ≤ l.length ∧ l.length ≤ L ∧ l.head? = some h ∧ (∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧ Cond η l

def U (ν μ : ℕ) : ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, _ => ∅
  | L + 1, η, h => if ν ≤ h ∧ h ≤ μ then
      insert [h] ((Finset.Ico ν (if η % 2 = 0 then h else h + 1)).biUnion
        (fun h' => (U ν μ L (η + 1) h').image (List.cons h)))
    else ∅

theorem mem_U (ν μ : ℕ) : ∀ L η h l, l ∈ U ν μ L η h ↔ P ν μ L η h l := by
  intro L
  induction L with
  | zero =>
    intro η h l
    simp only [U, Finset.notMem_empty, false_iff, P]
    omega
  | succ L ih =>
    intro η h l
    simp only [U]
    by_cases hg : ν ≤ h ∧ h ≤ μ
    · rw [if_pos hg, Finset.mem_insert, Finset.mem_biUnion]
      simp only [Finset.mem_image, ih]
      constructor
      · rintro (rfl | ⟨h', hh', t, ht, rfl⟩)
        · exact ⟨by simp, by simp, rfl, by simpa using hg, cond_single _ _⟩
        · obtain ⟨t1, t2, t3, t4, t5⟩ := ht
          rw [Finset.mem_Ico] at hh'
          obtain ⟨b, t', rfl⟩ : ∃ b t', t = b :: t' := by
            cases t with
            | nil => simp at t1
            | cons b t' => exact ⟨b, t', rfl⟩
          simp only [List.head?_cons, Option.some.injEq] at t3
          subst t3
          refine ⟨by simp, by simp at t2 ⊢; omega, rfl, ?_, ?_⟩
          · intro m hm
            simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact hg
            · exact t4 m (List.mem_cons.mpr hm)
          · rw [cond_cons]
            refine ⟨?_, t5⟩
            split_ifs at hh' ⊢ <;> omega
      · rintro ⟨p1, p2, p3, p4, p5⟩
        match l, p1, p3, p5 with
        | [a], _, p3, _ =>
          left; simp at p3; rw [p3]
        | a :: b :: t, _, p3, p5 =>
          right
          simp only [List.head?_cons, Option.some.injEq] at p3
          subst p3
          rw [cond_cons] at p5
          refine ⟨b, ?_, b :: t, ⟨by simp, by simp at p2 ⊢; omega, rfl, ?_, p5.2⟩, rfl⟩
          · rw [Finset.mem_Ico]
            have hb := p4 b (by simp)
            have := p5.1
            split_ifs at this ⊢ <;> omega
          · intro m hm; exact p4 m (List.mem_cons_of_mem _ hm)
    · rw [if_neg hg]
      constructor
      · intro hl; exact absurd hl (Finset.notMem_empty l)
      rintro ⟨p1, p2, p3, p4, p5⟩
      exfalso
      apply hg
      apply p4 h
      cases l with
      | nil => simp at p3
      | cons a t => simp at p3; simp [p3]

theorem fib_a (r : ℕ) : 1 + ∑ k ∈ Finset.range (r + 1), Nat.fib (2 * k + 2) = Nat.fib (2 * r + 3) := by
  induction r with
  | zero => simp [Nat.fib_add_two]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have e1 : 2 * (r + 1) + 3 = (2 * r + 3) + 2 := by ring
    have e2 : 2 * (r + 1) + 2 = (2 * r + 3) + 1 := by ring
    rw [e1, e2, Nat.fib_add_two (n := 2 * r + 3)]

theorem fib_b (r : ℕ) : 1 + ∑ k ∈ Finset.range r, Nat.fib (2 * k + 3) = Nat.fib (2 * r + 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have e1 : 2 * (r + 1) + 2 = (2 * r + 2) + 2 := by ring
    have e2 : 2 * r + 3 = (2 * r + 2) + 1 := by ring
    rw [e1, e2, Nat.fib_add_two (n := 2 * r + 2)]

theorem U_head (ν μ L η h : ℕ) : ∀ t ∈ U ν μ L η h, t.head? = some h ∧ 1 ≤ t.length := by
  intro t ht
  rw [mem_U] at ht
  exact ⟨ht.2.2.1, ht.1⟩

theorem card_U (ν μ L η h : ℕ) (hg : ν ≤ h ∧ h ≤ μ) :
    (U ν μ (L + 1) η h).card =
      1 + ∑ h' ∈ Finset.Ico ν (if η % 2 = 0 then h else h + 1), (U ν μ L (η + 1) h').card := by
  simp only [U, if_pos hg]
  rw [Finset.card_insert_of_notMem, Finset.card_biUnion, add_comm]
  · congr 1
    apply Finset.sum_congr rfl
    intro h' _
    exact Finset.card_image_of_injective _ (List.cons_injective)
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_image] at hxa hxb
    obtain ⟨t1, ht1, rfl⟩ := hxa
    obtain ⟨t2, ht2, e⟩ := hxb
    have := List.cons_injective e
    subst this
    have h1 := (U_head _ _ _ _ _ t2 ht1).1
    have h2 := (U_head _ _ _ _ _ t2 ht2).1
    rw [h1] at h2
    exact hab (Option.some.inj h2)
  · rw [Finset.mem_biUnion]
    rintro ⟨h', _, hx⟩
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, e⟩ := hx
    have := (U_head _ _ _ _ _ t ht).2
    have := List.cons_injective e
    subst this
    simp at *

theorem count (ν μ : ℕ) : ∀ L η h, ν ≤ h → h ≤ μ →
    (η % 2 = 1 → 2 * (h - ν) + 2 ≤ L → (U ν μ L η h).card = Nat.fib (2 * (h - ν) + 3)) ∧
    (η % 2 = 0 → 2 * (h - ν) + 1 ≤ L → (U ν μ L η h).card = Nat.fib (2 * (h - ν) + 2)) := by
  intro L
  induction L with
  | zero => intro η h _ _; constructor <;> intro _ hL <;> omega
  | succ L ih =>
    intro η h h1 h2
    rw [card_U ν μ L η h ⟨h1, h2⟩]
    constructor
    · intro he hL
      rw [if_neg (by omega)]
      have : ∑ h' ∈ Finset.Ico ν (h + 1), (U ν μ L (η + 1) h').card =
          ∑ k ∈ Finset.range (h - ν + 1), Nat.fib (2 * k + 2) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have e : h + 1 - ν = h - ν + 1 := by omega
        rw [e]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have := (ih (η + 1) (ν + k) (by omega) (by omega)).2 (by omega) (by omega)
        rw [this]
        congr 2
        omega
      rw [this, fib_a]
    · intro he hL
      rw [if_pos he]
      have : ∑ h' ∈ Finset.Ico ν h, (U ν μ L (η + 1) h').card =
          ∑ k ∈ Finset.range (h - ν), Nat.fib (2 * k + 3) := by
        rw [Finset.sum_Ico_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have := (ih (η + 1) (ν + k) (by omega) (by omega)).1 (by omega) (by omega)
        rw [this]
        congr 2
        omega
      rw [this, fib_b]

theorem F_eq (n ν μ η : ℕ) : F n ν μ η = ↑(U ν μ (2 * n) η μ) := by
  ext l
  rw [Finset.mem_coe, mem_U]
  rfl

end OMA.X_arxiv_2403_19804

open OMA.X_arxiv_2403_19804 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
  intro n ν μ h1 h2 h3
  rw [F_eq, F_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨(count ν μ (2 * n) 1 μ h2 le_rfl).1 rfl (by omega),
    (count ν μ (2 * n) 2 μ h2 le_rfl).2 rfl (by omega)⟩
