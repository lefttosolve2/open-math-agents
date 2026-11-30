import OMAStatements.S_oeis_a264613
import Mathlib

/-!
# OEIS A264613: zeros at -1 of Shevelev's up-down basis polynomials

Credit: @yigitcaneym

Moses' conjectured g.f. holds: `{-1, k} = 0` exactly for `k = 2^(2j+1)` and `k = 3*2^a - 1` (`a ≥ 1`).

Proof idea. `{x, k}` is the descent polynomial `d(I; x)` of Diaz-Lopez, Harris, Insko, Omar and Sagan
(Discrete Math. 342 (2019)), with `I` the set of 1-bit positions of `k`. Everything is derived algebraically
from MacMahon's recursion `d(I;x) = C(x,m) d(I-;m) - d(I-;x)`:
* the remove-the-maximum recursion `d(I;x+1) = d(I;x) + sum over L(I)`, proved by induction;
* positivity at integers `n > max I`, and Prop. 3.9 `|d(I;-1)| ≤ d(I;n)` for `n ≥ max I + 2`, with its
  equality case (only `I = [1,m]`, `n = m + 2`);
* Prop. 3.10, the sign of `d(I;-1)`;
* hence `d(I;-1) = 0` iff `I = {m}` with `m` even, or `I = [1,a] ∪ {a+2}`.
The enumeration of these `k` satisfies the conjectured rational generating function.
-/

/-! Algebraic core for OEIS A264613: zeros at `-1` of descent polynomials. -/

namespace OMA.A264613A

open Finset

/-- Generalized binomial coefficient, as in the statement. -/
noncomputable def binom (x : ℚ) (t : ℕ) : ℚ :=
  (descPochhammer ℚ t).eval x / (t.factorial : ℚ)

lemma binom_zero (x : ℚ) : binom x 0 = 1 := by simp [binom]

lemma binom_nat (t m : ℕ) : binom (t : ℚ) m = ((t.descFactorial m : ℕ) : ℚ) / (m.factorial : ℚ) := by
  simp [binom, descPochhammer_eval_eq_descFactorial]

lemma binom_nat_lt {t m : ℕ} (h : t < m) : binom (t : ℚ) m = 0 := by
  rw [binom_nat, Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

lemma binom_self (m : ℕ) : binom (m : ℚ) m = 1 := by
  rw [binom_nat, Nat.descFactorial_self]
  have : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  field_simp

lemma binom_succ (x : ℚ) (m : ℕ) : binom (x + 1) (m + 1) = binom x (m + 1) + binom x m := by
  have h1 : (descPochhammer ℚ (m + 1)).eval (x + 1) = (x + 1) * (descPochhammer ℚ m).eval x := by
    rw [descPochhammer_succ_left]; simp
  have h2 : (descPochhammer ℚ (m + 1)).eval x = (descPochhammer ℚ m).eval x * (x - m) := by
    rw [descPochhammer_succ_right]; simp
  simp only [binom, h1, h2, Nat.factorial_succ, Nat.cast_mul]
  have : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have h3 : ((m : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma binom_neg_one (m : ℕ) : binom (-1) m = (-1) ^ m := by
  induction m with
  | zero => simp [binom_zero]
  | succ m ih =>
    have h := binom_succ (-1) m
    have h0 : binom ((-1 : ℚ) + 1) (m + 1) = 0 := by
      have := binom_nat_lt (t := 0) (m := m + 1) (by omega)
      simpa using this
    rw [h0, ih] at h
    rw [pow_succ]; linarith

lemma binom_neg_two (m : ℕ) : binom (-2) m = (-1) ^ m * ((m : ℚ) + 1) := by
  induction m with
  | zero => simp [binom_zero]
  | succ m ih =>
    have h := binom_succ (-2) m
    have h0 : ((-2 : ℚ) + 1) = -1 := by norm_num
    rw [h0, binom_neg_one, ih] at h
    rw [pow_succ] at h ⊢
    push_cast
    linarith

lemma binom_succ_self (a : ℕ) : binom ((a : ℚ) + 1) a = (a : ℚ) + 1 := by
  have e : ((a : ℚ) + 1) = ((a + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [e, binom_nat]
  have h := Nat.factorial_mul_descFactorial (n := a + 1) (k := a) (by omega)
  have h1 : (a + 1 - a) = 1 := by omega
  rw [h1, Nat.factorial_one, one_mul, Nat.factorial_succ] at h
  rw [h]
  have : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  push_cast
  field_simp

/-- The descent polynomial, defined by MacMahon's recursion on the maximum. -/
noncomputable def D (B : Finset ℕ) (x : ℚ) : ℚ :=
  if h : B.Nonempty then
    binom x (B.max' h) * D (B.erase (B.max' h)) (B.max' h) - D (B.erase (B.max' h)) x
  else 1
termination_by B.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem (Finset.max'_mem _ _)

lemma D_empty (x : ℚ) : D ∅ x = 1 := by
  rw [D]; simp

lemma D_insert {t : ℕ} {X : Finset ℕ} (hX : ∀ s ∈ X, s < t) (x : ℚ) :
    D (insert t X) x = binom x t * D X t - D X x := by
  have hne : (insert t X).Nonempty := Finset.insert_nonempty t X
  have hmax : (insert t X).max' hne = t := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · exact (hX y hy).le
    · exact Finset.le_max' _ _ (Finset.mem_insert_self t X)
  have htX : t ∉ X := fun h => lt_irrefl t (hX t h)
  have herase : (insert t X).erase t = X := Finset.erase_insert htX
  rw [D, dif_pos hne]
  simp only [hmax, herase]

/-- All elements positive. -/
def Pos (B : Finset ℕ) : Prop := ∀ s ∈ B, 0 < s

/-- Maximum of a finite set of naturals (`0` for the empty set). -/
def mx (B : Finset ℕ) : ℕ := B.sup id

lemma mx_empty : mx ∅ = 0 := rfl

lemma le_mx {B : Finset ℕ} {s : ℕ} (h : s ∈ B) : s ≤ mx B := Finset.le_sup (f := id) h

lemma mx_insert {t : ℕ} {X : Finset ℕ} (hX : ∀ s ∈ X, s < t) : mx (insert t X) = t := by
  unfold mx
  rw [Finset.sup_insert]
  apply max_eq_left
  apply Finset.sup_le
  intro s hs
  exact (hX s hs).le

lemma mx_lt {X : Finset ℕ} {t : ℕ} (ht : 0 < t) (hX : ∀ s ∈ X, s < t) : mx X < t := by
  unfold mx
  exact (Finset.sup_lt_iff (show (⊥ : ℕ) < t from ht)).2 (fun s hs => hX s hs)

lemma mx_mem {B : Finset ℕ} (h : B.Nonempty) : mx B ∈ B := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup B h id
  unfold mx; rw [he]; exact hi

lemma pos_insert {t : ℕ} {X : Finset ℕ} (h : Pos (insert t X)) : 0 < t ∧ Pos X :=
  ⟨h t (Finset.mem_insert_self t X), fun s hs => h s (Finset.mem_insert_of_mem hs)⟩

lemma D_mem (B : Finset ℕ) : ∀ t ∈ B, D B (t : ℚ) = 0 := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert a X hX ih =>
    intro t ht
    rw [D_insert hX]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [binom_self]; ring
    · rw [binom_nat_lt (hX t ht), ih t ht]; ring

lemma D_zero (B : Finset ℕ) (hB : Pos B) : D B 0 = (-1) ^ B.card := by
  induction B using Finset.induction_on_max with
  | empty => simp [D_empty]
  | insert a X hX ih =>
    obtain ⟨ha, hXp⟩ := pos_insert hB
    have haX : a ∉ X := fun h => lt_irrefl a (hX a h)
    rw [D_insert hX, Finset.card_insert_of_notMem haX, ih hXp]
    have : binom (0 : ℚ) a = 0 := by
      have := binom_nat_lt (t := 0) (m := a) ha; simpa using this
    rw [this, pow_succ]; ring

/-- The list of sets in the remove-the-maximum recursion (Thm 2.4 of Diaz-Lopez et al.). -/
def L (B : Finset ℕ) : List (Finset ℕ) :=
  if h : B.Nonempty then
    (L (B.erase (B.max' h))).map (insert (B.max' h - 1)) ++
      (if B.max' h - 1 ∈ B.erase (B.max' h) then []
       else if B.max' h = 1 then [∅]
       else [insert (B.max' h - 1) (B.erase (B.max' h)), B.erase (B.max' h)])
  else []
termination_by B.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem _ _)

lemma L_empty : L ∅ = [] := by rw [L]; simp

lemma L_insert {t : ℕ} {X : Finset ℕ} (hX : ∀ s ∈ X, s < t) :
    L (insert t X) = (L X).map (insert (t - 1)) ++
      (if t - 1 ∈ X then [] else if t = 1 then [∅] else [insert (t - 1) X, X]) := by
  have hne : (insert t X).Nonempty := Finset.insert_nonempty t X
  have hmax : (insert t X).max' hne = t := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · exact (hX y hy).le
    · exact Finset.le_max' _ _ (Finset.mem_insert_self t X)
  have htX : t ∉ X := fun h => lt_irrefl t (hX t h)
  have herase : (insert t X).erase t = X := Finset.erase_insert htX
  rw [L, dif_pos hne]
  simp only [hmax, herase]

lemma L_prop (B : Finset ℕ) (hB : Pos B) : ∀ Y ∈ L B, Pos Y ∧ ∀ s ∈ Y, s < mx B := by
  induction B using Finset.induction_on_max with
  | empty => simp [L_empty]
  | insert t X hX ih =>
    obtain ⟨ht, hXp⟩ := pos_insert hB
    rw [mx_insert hX, L_insert hX]
    intro Y hY
    rcases List.mem_append.mp hY with hY | hY
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
      have hXne : X.Nonempty := by
        rcases Finset.eq_empty_or_nonempty X with h | h
        · subst h; simp [L_empty] at hZ
        · exact h
      obtain ⟨x0, hx0⟩ := hXne
      have h1 := hXp x0 hx0
      have h2 := hX x0 hx0
      obtain ⟨hZp, hZb⟩ := ih hXp Z hZ
      have hmX := mx_lt ht hX
      refine ⟨?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · omega
        · exact hZp s hs
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · omega
        · have := hZb s hs; omega
    · by_cases h1 : t - 1 ∈ X
      · simp [h1] at hY
      · by_cases h2 : t = 1
        · have hY' : Y = ∅ := by
            rw [if_neg h1, if_pos h2] at hY; simpa using hY
          subst hY'; simp [Pos]
        · simp only [h1, h2, if_false, List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with rfl | rfl
          · refine ⟨?_, ?_⟩
            · intro s hs
              rcases Finset.mem_insert.mp hs with rfl | hs
              · omega
              · exact hXp s hs
            · intro s hs
              rcases Finset.mem_insert.mp hs with rfl | hs
              · omega
              · exact hX s hs
          · exact ⟨hXp, hX⟩

lemma L_ne_nil (B : Finset ℕ) (hB : Pos B) (hne : B.Nonempty) : L B ≠ [] := by
  induction B using Finset.induction_on_max with
  | empty => simp at hne
  | insert t X hX ih =>
    obtain ⟨ht, hXp⟩ := pos_insert hB
    rw [L_insert hX]
    by_cases h1 : t - 1 ∈ X
    · have : L X ≠ [] := ih hXp ⟨t - 1, h1⟩
      simp [h1, this]
    · rw [if_neg h1]
      by_cases h2 : t = 1
      · rw [if_pos h2]; simp
      · rw [if_neg h2]; simp

lemma sum_insert_aux (t : ℕ) (x : ℚ) :
    ∀ l : List (Finset ℕ), (∀ Z ∈ l, ∀ s ∈ Z, s < t) →
      (l.map (fun Z => D (insert t Z) x)).sum =
        binom x t * (l.map (fun Z => D Z t)).sum - (l.map (fun Z => D Z x)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons Z l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    rw [D_insert (h Z (List.mem_cons_self ..)), ih (fun W hW => h W (List.mem_cons_of_mem _ hW))]
    ring

lemma D_succ (B : Finset ℕ) (hB : Pos B) (x : ℚ) :
    D B (x + 1) = D B x + ((L B).map (fun Y => D Y x)).sum := by
  induction B using Finset.induction_on_max generalizing x with
  | empty => simp [D_empty, L_empty]
  | insert t X hX ih =>
    obtain ⟨ht, hXp⟩ := pos_insert hB
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hu : u + 1 - 1 = u := by omega
    rw [L_insert hX, D_insert hX, D_insert hX, hu, List.map_append, List.sum_append, List.map_map]
    have hb : binom (x + 1) (u + 1) = binom x (u + 1) + binom x u := binom_succ x u
    -- the mapped part
    have hmap : ((L X).map ((fun Y => D Y x) ∘ insert u)).sum =
        binom x u * ((L X).map (fun Z => D Z u)).sum - ((L X).map (fun Z => D Z x)).sum := by
      have := sum_insert_aux u x (L X) (by
        intro Z hZ s hs
        have h1 := (L_prop X hXp Z hZ).2 s hs
        have h2 := mx_lt ht hX
        omega)
      simpa [Function.comp_def] using this
    have ihx := ih hXp x
    have ihu := ih hXp (u : ℚ)
    have hcast : ((u : ℚ) + 1) = ((u + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hcast] at ihu
    rw [hmap, hb, ihx]
    by_cases h1 : u ∈ X
    · have h0 : D X (u : ℚ) = 0 := D_mem X u h1
      simp only [h1, if_true, List.map_nil, List.sum_nil]
      rw [h0] at ihu
      have : ((L X).map (fun Z => D Z (u : ℚ))).sum = D X ((u + 1 : ℕ) : ℚ) := by linarith
      rw [this]; ring
    · by_cases h2 : u + 1 = 1
      · have hu0 : u = 0 := by omega
        subst hu0
        have hXe : X = ∅ := by
          ext s; constructor
          · intro hs; have := hX s hs; have := hXp s hs; omega
          · intro hs; simp at hs
        subst hXe
        simp [D_empty, L_empty, binom_zero]
      · simp only [h1, h2, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have hXu : ∀ s ∈ X, s < u := by
          intro s hs; have := hX s hs
          have : s ≠ u := fun h => h1 (h ▸ hs)
          omega
        rw [D_insert hXu]
        have : ((L X).map (fun Z => D Z (u : ℚ))).sum = D X ((u + 1 : ℕ) : ℚ) - D X u := by linarith
        rw [this]; ring

lemma sum_ge_length (l : List (Finset ℕ)) (f : Finset ℕ → ℚ) (h : ∀ Y ∈ l, 1 ≤ f Y) :
    (l.length : ℚ) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons Y l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h Y (List.mem_cons_self ..)
    have h2 := ih (fun W hW => h W (List.mem_cons_of_mem _ hW))
    push_cast; linarith

lemma abs_sum_le (l : List (Finset ℕ)) (f g : Finset ℕ → ℚ) (h : ∀ Y ∈ l, |f Y| ≤ g Y) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons Y l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h Y (List.mem_cons_self ..)
    have h2 := ih (fun W hW => h W (List.mem_cons_of_mem _ hW))
    calc |f Y + (l.map f).sum| ≤ |f Y| + |(l.map f).sum| := abs_add_le _ _
      _ ≤ g Y + (l.map g).sum := add_le_add h1 h2

lemma sum_le_sum_of_le (l : List (Finset ℕ)) (f g : Finset ℕ → ℚ) (h : ∀ Y ∈ l, f Y ≤ g Y) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons Y l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h Y (List.mem_cons_self ..)) (ih (fun W hW => h W (List.mem_cons_of_mem _ hW)))

/-- Positivity and growth, by strong induction on the maximum. -/
theorem D_pos : ∀ m : ℕ, ∀ B : Finset ℕ, Pos B → mx B = m →
    ∀ n : ℕ, m < n → 1 ≤ D B n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro B hB hm n hn
  rcases Finset.eq_empty_or_nonempty B with hBe | hBne
  · subst hBe; simp [D_empty]
  · -- every Y in L B is positive at all n ≥ m
    have hY : ∀ k : ℕ, m ≤ k → ∀ Y ∈ L B, 1 ≤ D Y k := by
      intro k hk Y hYm
      obtain ⟨hYp, hYb⟩ := L_prop B hB Y hYm
      have hm0 : 0 < m := hm ▸ hB _ (mx_mem hBne)
      have hlt : mx Y < m := hm ▸ mx_lt (hm ▸ hm0) hYb
      exact ihm (mx Y) hlt Y hYp rfl k (by omega)
    have hstep : ∀ k : ℕ, m ≤ k → D B k + 1 ≤ D B (k + 1 : ℕ) := by
      intro k hk
      have h1 := D_succ B hB (k : ℚ)
      have h2 := sum_ge_length (L B) (fun Y => D Y k) (hY k hk)
      have h3 : (1 : ℚ) ≤ (L B).length := by
        have := L_ne_nil B hB hBne
        have : 0 < (L B).length := List.length_pos_iff.mpr this
        exact_mod_cast this
      push_cast
      linarith
    have hDm : D B (m : ℚ) = 0 := by rw [← hm]; exact D_mem B _ (mx_mem hBne)
    have key : ∀ j : ℕ, (j : ℚ) ≤ D B ((m + j : ℕ) : ℚ) := by
      intro j
      induction j with
      | zero => simp [hDm]
      | succ j ihj =>
        have := hstep (m + j) (by omega)
        rw [show m + (j + 1) = m + j + 1 by omega]
        push_cast at this ihj ⊢
        linarith
    have := key (n - m)
    rw [show m + (n - m) = n by omega] at this
    have : (1 : ℚ) ≤ ((n - m : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n - m by omega)
    linarith

lemma D_pos' (B : Finset ℕ) (hB : Pos B) (n : ℕ) (hn : mx B < n) : 1 ≤ D B n :=
  D_pos (mx B) B hB rfl n hn

lemma D_grow (B : Finset ℕ) (hB : Pos B) (k : ℕ) (hk : mx B ≤ k) :
    D B k + (L B).length ≤ D B (k + 1 : ℕ) := by
  have h1 := D_succ B hB (k : ℚ)
  have h2 := sum_ge_length (L B) (fun Y => D Y k) (by
    intro Y hYm
    obtain ⟨hYp, hYb⟩ := L_prop B hB Y hYm
    apply D_pos' Y hYp
    rcases Finset.eq_empty_or_nonempty Y with hYe | ⟨y, hy⟩
    · subst hYe
      rcases Finset.eq_empty_or_nonempty B with hBe | hBne
      · subst hBe; simp [L_empty] at hYm
      · have := hB _ (mx_mem hBne); rw [mx_empty]; omega
    · have h0 : 0 < mx B := by have := hYb y hy; omega
      have := mx_lt h0 hYb; omega)
  push_cast
  linarith

lemma D_mono (B : Finset ℕ) (hB : Pos B) (k j : ℕ) (hk : mx B ≤ k) :
    D B k + j * (L B).length ≤ D B (k + j : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := D_grow B hB (k + j) (by omega)
    rw [show k + (j + 1) = k + j + 1 by omega]
    push_cast at this ih ⊢
    nlinarith

/-- Prop 3.9 of Diaz-Lopez et al. with the equality case. -/
theorem D_bound : ∀ m : ℕ, ∀ B : Finset ℕ, Pos B → mx B = m → ∀ n : ℕ, m + 2 ≤ n →
    |D B (-1)| ≤ D B n ∧ (B.Nonempty → |D B (-1)| = D B n → (L B).length = 1 ∧ n = m + 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro B hB hm n hn
  rcases Finset.eq_empty_or_nonempty B with hBe | hBne
  · subst hBe; simp [D_empty]
  · have hm0 : 0 < m := hm ▸ hB _ (mx_mem hBne)
    have hYlt : ∀ Y ∈ L B, Pos Y ∧ mx Y < m := by
      intro Y hYm
      obtain ⟨hYp, hYb⟩ := L_prop B hB Y hYm
      exact ⟨hYp, hm ▸ mx_lt (hm ▸ hm0) hYb⟩
    -- at -1
    have hneg := D_succ B hB (-1)
    rw [show ((-1 : ℚ) + 1) = 0 by norm_num, D_zero B hB] at hneg
    have habs1 : |((-1 : ℚ)) ^ B.card| = 1 := by simp
    have hA : |((L B).map (fun Y => D Y (-1))).sum| ≤ ((L B).map (fun Y => D Y ((m + 1 : ℕ) : ℚ))).sum :=
      abs_sum_le _ _ _ (by
        intro Y hYm
        obtain ⟨hYp, hlt⟩ := hYlt Y hYm
        exact (ihm (mx Y) hlt Y hYp rfl (m + 1) (by omega)).1)
    have hDm1 : 1 ≤ D B ((m + 1 : ℕ) : ℚ) := D_pos' B hB (m + 1) (by omega)
    have hsucc := D_succ B hB ((m + 1 : ℕ) : ℚ)
    rw [show ((m + 1 : ℕ) : ℚ) + 1 = ((m + 2 : ℕ) : ℚ) by push_cast; ring] at hsucc
    have hDB : D B (-1) = (-1) ^ B.card - ((L B).map (fun Y => D Y (-1))).sum := by linarith
    have hbound2 : |D B (-1)| ≤ D B ((m + 2 : ℕ) : ℚ) := by
      rw [hDB]
      calc |(-1 : ℚ) ^ B.card - ((L B).map (fun Y => D Y (-1))).sum|
          ≤ |(-1 : ℚ) ^ B.card| + |((L B).map (fun Y => D Y (-1))).sum| := abs_sub _ _
        _ ≤ 1 + ((L B).map (fun Y => D Y ((m + 1 : ℕ) : ℚ))).sum := by rw [habs1]; linarith
        _ ≤ D B ((m + 2 : ℕ) : ℚ) := by linarith
    have hlen : (1 : ℚ) ≤ (L B).length := by
      have : 0 < (L B).length := List.length_pos_iff.mpr (L_ne_nil B hB hBne)
      exact_mod_cast this
    have hmono := D_mono B hB (m + 2) (n - (m + 2)) (by omega)
    rw [show m + 2 + (n - (m + 2)) = n by omega] at hmono
    have hnn : (0 : ℚ) ≤ ((n - (m + 2) : ℕ) : ℚ) := by positivity
    refine ⟨by nlinarith, ?_⟩
    intro _ heq
    -- n = m + 2
    have hn2 : n = m + 2 := by
      by_contra hne
      have h1 : (1 : ℚ) ≤ ((n - (m + 2) : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n - (m + 2) by omega)
      nlinarith
    subst hn2
    refine ⟨?_, rfl⟩
    -- D B (m+1) = 1
    have h1 : D B ((m + 1 : ℕ) : ℚ) = 1 := by
      have : |D B (-1)| ≤ 1 + ((L B).map (fun Y => D Y ((m + 1 : ℕ) : ℚ))).sum := by
        rw [hDB]
        calc |(-1 : ℚ) ^ B.card - ((L B).map (fun Y => D Y (-1))).sum|
            ≤ |(-1 : ℚ) ^ B.card| + |((L B).map (fun Y => D Y (-1))).sum| := abs_sub _ _
          _ ≤ 1 + ((L B).map (fun Y => D Y ((m + 1 : ℕ) : ℚ))).sum := by rw [habs1]; linarith
      linarith
    -- D B (m+1) = D B m + sum ≥ length
    have hs := D_succ B hB (m : ℚ)
    rw [show (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; ring, h1] at hs
    have hDm : D B (m : ℚ) = 0 := by rw [← hm]; exact D_mem B _ (mx_mem hBne)
    rw [hDm] at hs
    have hge := sum_ge_length (L B) (fun Y => D Y m) (by
      intro Y hYm
      obtain ⟨hYp, hlt⟩ := hYlt Y hYm
      exact D_pos' Y hYp m hlt)
    have : ((L B).length : ℚ) ≤ 1 := by linarith
    have h2 : (L B).length ≤ 1 := by exact_mod_cast this
    have h3 : 0 < (L B).length := List.length_pos_iff.mpr (L_ne_nil B hB hBne)
    omega

/-- If the recursion list has length one, the set is an initial interval. -/
theorem L_length_one (B : Finset ℕ) (hB : Pos B) (hne : B.Nonempty) (h : (L B).length = 1) :
    B = Finset.Icc 1 (mx B) := by
  induction B using Finset.induction_on_max with
  | empty => simp at hne
  | insert t X hX ih =>
    obtain ⟨ht, hXp⟩ := pos_insert hB
    rw [mx_insert hX]
    rw [L_insert hX, List.length_append, List.length_map] at h
    by_cases h1 : t - 1 ∈ X
    · simp only [h1, if_true, List.length_nil, add_zero] at h
      have hXI := ih hXp ⟨t - 1, h1⟩ h
      have hmX : mx X = t - 1 := by
        apply le_antisymm
        · have := mx_lt ht hX; omega
        · exact le_mx h1
      rw [hmX] at hXI
      have ht2 : 2 ≤ t := by have := hXp _ h1; omega
      rw [hXI]
      ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    · by_cases h2 : t = 1
      · subst h2
        have hXe : X = ∅ := by
          ext s; constructor
          · intro hs; have := hX s hs; have := hXp s hs; omega
          · intro hs; simp at hs
        subst hXe
        decide
      · simp only [h1, h2, if_false, List.length_cons, List.length_nil] at h
        omega

lemma D_Icc (a : ℕ) (x : ℚ) : D (Finset.Icc 1 a) x = binom (x - 1) a := by
  induction a generalizing x with
  | zero => simp [D_empty, binom_zero]
  | succ a ih =>
    have hI : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hI, D_insert (by intro s hs; simp only [Finset.mem_Icc] at hs; omega), ih, ih]
    have e : ((a + 1 : ℕ) : ℚ) - 1 = (a : ℚ) := by push_cast; ring
    rw [e, binom_self]
    have := binom_succ (x - 1) a
    rw [sub_add_cancel] at this
    rw [this]; ring

lemma neg_one_pow_cases (n : ℕ) : (-1 : ℚ) ^ n = 1 ∨ (-1 : ℚ) ^ n = -1 := by
  rcases Nat.even_or_odd n with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

/-- Prop 3.10 of Diaz-Lopez et al.: the sign of `D B (-1)`. -/
theorem D_sign (B : Finset ℕ) (hB : Pos B) : 0 ≤ (-1 : ℚ) ^ (mx B) * D B (-1) := by
  induction B using Finset.induction_on_max with
  | empty => simp [D_empty, mx_empty]
  | insert t X hX ih =>
    obtain ⟨ht, hXp⟩ := pos_insert hB
    have ihX := ih hXp
    rw [mx_insert hX, D_insert hX, binom_neg_one]
    have hmX := mx_lt ht hX
    have hDt : 1 ≤ D X (t : ℚ) := D_pos' X hXp t hmX
    have hsq : (-1 : ℚ) ^ t * (-1 : ℚ) ^ t = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have expand : (-1 : ℚ) ^ t * ((-1) ^ t * D X t - D X (-1)) = D X t - (-1) ^ t * D X (-1) := by
      rw [mul_sub, ← mul_assoc, hsq, one_mul]
    rw [expand]
    rcases Nat.even_or_odd t with het | hot <;> rcases Nat.even_or_odd (mx X) with hem | hom
    · -- same parity
      have hge : mx X + 2 ≤ t := by
        obtain ⟨r, hr⟩ := het; obtain ⟨q, hq⟩ := hem; omega
      have hb := (D_bound (mx X) X hXp rfl t hge).1
      rw [het.neg_one_pow] at ⊢; rw [hem.neg_one_pow] at ihX
      have := le_abs_self (D X (-1)); linarith
    · rw [het.neg_one_pow]; rw [hom.neg_one_pow] at ihX; linarith
    · rw [hot.neg_one_pow]; rw [hem.neg_one_pow] at ihX; linarith
    · have hge : mx X + 2 ≤ t := by
        obtain ⟨r, hr⟩ := hot; obtain ⟨q, hq⟩ := hom; omega
      have hb := (D_bound (mx X) X hXp rfl t hge).1
      rw [hot.neg_one_pow]; rw [hom.neg_one_pow] at ihX
      have := neg_abs_le (D X (-1)); linarith

/-- The zeros at `-1`. -/
theorem D_neg_one_eq_zero_iff (B : Finset ℕ) (hB : Pos B) :
    D B (-1) = 0 ↔ (∃ m, 0 < m ∧ Even m ∧ B = {m}) ∨ (∃ a, 1 ≤ a ∧ B = insert (a + 2) (Finset.Icc 1 a)) := by
  constructor
  · intro h0
    rcases Finset.eq_empty_or_nonempty B with hBe | hBne
    · subst hBe; simp [D_empty] at h0
    · set t := B.max' hBne with ht_def
      set X := B.erase t with hX_def
      have hX : ∀ s ∈ X, s < t := by
        intro s hs
        have hs' := Finset.mem_erase.mp hs
        exact lt_of_le_of_ne (Finset.le_max' B s hs'.2) hs'.1
      have hBX : B = insert t X := (Finset.insert_erase (Finset.max'_mem B hBne)).symm
      have hXp : Pos X := fun s hs => hB s (Finset.mem_of_mem_erase hs)
      have ht : 0 < t := hB t (Finset.max'_mem B hBne)
      rw [hBX, D_insert hX, binom_neg_one] at h0
      have hmX := mx_lt ht hX
      have hDt : 1 ≤ D X (t : ℚ) := D_pos' X hXp t hmX
      have hs := D_sign X hXp
      rcases Nat.even_or_odd t with het | hot <;> rcases Nat.even_or_odd (mx X) with hem | hom
      · rw [het.neg_one_pow] at h0; rw [hem.neg_one_pow] at hs
        have hge : mx X + 2 ≤ t := by obtain ⟨r, hr⟩ := het; obtain ⟨q, hq⟩ := hem; omega
        have heq : |D X (-1)| = D X t := by rw [abs_of_nonneg (by linarith)]; linarith
        rcases Finset.eq_empty_or_nonempty X with hXe | hXne
        · left; exact ⟨t, ht, het, by rw [hBX, hXe]; rfl⟩
        · right
          obtain ⟨hl, ht2⟩ := (D_bound (mx X) X hXp rfl t hge).2 hXne heq
          have hXI := L_length_one X hXp hXne hl
          have h1 : 1 ≤ mx X := by have := hXp _ (mx_mem hXne); omega
          exact ⟨mx X, h1, by rw [hBX, ht2, ← hXI]⟩
      · rw [het.neg_one_pow] at h0; rw [hom.neg_one_pow] at hs; linarith
      · rw [hot.neg_one_pow] at h0; rw [hem.neg_one_pow] at hs; linarith
      · rw [hot.neg_one_pow] at h0; rw [hom.neg_one_pow] at hs
        have hge : mx X + 2 ≤ t := by obtain ⟨r, hr⟩ := hot; obtain ⟨q, hq⟩ := hom; omega
        have heq : |D X (-1)| = D X t := by rw [abs_of_nonpos (by linarith)]; linarith
        rcases Finset.eq_empty_or_nonempty X with hXe | hXne
        · rw [hXe, mx_empty] at hom; exact absurd hom (by decide)
        · right
          obtain ⟨hl, ht2⟩ := (D_bound (mx X) X hXp rfl t hge).2 hXne heq
          have hXI := L_length_one X hXp hXne hl
          have h1 : 1 ≤ mx X := by have := hXp _ (mx_mem hXne); omega
          exact ⟨mx X, h1, by rw [hBX, ht2, ← hXI]⟩
  · rintro (⟨m, hm, hev, rfl⟩ | ⟨a, ha, rfl⟩)
    · have : ({m} : Finset ℕ) = insert m ∅ := rfl
      rw [this, D_insert (by simp), binom_neg_one, hev.neg_one_pow, D_empty, D_empty]; ring
    · rw [D_insert (by intro s hs; simp only [Finset.mem_Icc] at hs; omega), binom_neg_one,
        D_Icc, D_Icc]
      rw [show ((a + 2 : ℕ) : ℚ) - 1 = (a : ℚ) + 1 by push_cast; ring, binom_succ_self,
        show (-1 : ℚ) - 1 = -2 by norm_num, binom_neg_two, pow_add]
      ring


end OMA.A264613A

namespace OMA.A264613C

def S (k : ℕ) : Prop := (∃ j : ℕ, k = 2 ^ (2 * j + 1)) ∨ (∃ a : ℕ, 1 ≤ a ∧ k = 3 * 2 ^ a - 1)

def g (n : ℕ) : ℕ :=
  if n % 3 = 0 then 3 * 4 ^ (n / 3) - 1
  else if n % 3 = 1 then 6 * 4 ^ (n / 3) - 1 else 8 * 4 ^ (n / 3)

lemma g_rec (m : ℕ) : g (m + 6) + 4 * g m = 5 * g (m + 3) := by
  unfold g
  have h1 : (m + 6) % 3 = m % 3 := by omega
  have h2 : (m + 6) / 3 = m / 3 + 2 := by omega
  have h3 : (m + 3) % 3 = m % 3 := by omega
  have h4 : (m + 3) / 3 = m / 3 + 1 := by omega
  have h5 : 1 ≤ 4 ^ (m / 3) := Nat.one_le_pow _ _ (by norm_num)
  rw [h1, h2, h3, h4, pow_succ, pow_succ]
  split_ifs <;> omega

lemma g_lt_succ (n : ℕ) : g n < g (n + 1) := by
  unfold g
  have h5 : 1 ≤ 4 ^ (n / 3) := Nat.one_le_pow _ _ (by norm_num)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · have h1 : (n + 1) % 3 = 1 := by omega
    have h2 : (n + 1) / 3 = n / 3 := by omega
    rw [h1, h2]; simp [h]; omega
  · have h1 : (n + 1) % 3 = 2 := by omega
    have h2 : (n + 1) / 3 = n / 3 := by omega
    rw [h1, h2]; simp [h]; omega
  · have h1 : (n + 1) % 3 = 0 := by omega
    have h2 : (n + 1) / 3 = n / 3 + 1 := by omega
    rw [h1, h2, pow_succ]; simp [h]; omega

lemma g_strictMono : StrictMono g := strictMono_nat_of_lt_succ g_lt_succ

lemma g_mem (n : ℕ) : S (g n) := by
  unfold g S
  have e : ∀ q : ℕ, 4 ^ q = 2 ^ (2 * q) := fun q => by rw [pow_mul]; norm_num
  split_ifs with h0 h1
  · rcases Nat.eq_zero_or_pos (n / 3) with hq | hq
    · left; exact ⟨0, by rw [hq]; norm_num⟩
    · right; exact ⟨2 * (n / 3), by omega, by rw [e]⟩
  · right; exact ⟨2 * (n / 3) + 1, by omega, by rw [e, pow_succ]; ring_nf⟩
  · left; exact ⟨n / 3 + 1, by rw [e]; ring_nf⟩

lemma g_surj (k : ℕ) (hk : S k) : ∃ n, g n = k := by
  have e : ∀ q : ℕ, 2 ^ (2 * q) = 4 ^ q := fun q => by rw [pow_mul]; norm_num
  have g0 : ∀ q, g (3 * q) = 3 * 4 ^ q - 1 := fun q => by
    unfold g; rw [if_pos (by omega), (by omega : 3 * q / 3 = q)]
  have g1 : ∀ q, g (3 * q + 1) = 6 * 4 ^ q - 1 := fun q => by
    unfold g; rw [if_neg (by omega), if_pos (by omega), (by omega : (3 * q + 1) / 3 = q)]
  have g2 : ∀ q, g (3 * q + 2) = 8 * 4 ^ q := fun q => by
    unfold g; rw [if_neg (by omega), if_neg (by omega), (by omega : (3 * q + 2) / 3 = q)]
  rcases hk with ⟨j, rfl⟩ | ⟨a, ha, rfl⟩
  · rcases j with _ | q
    · exact ⟨0, rfl⟩
    · refine ⟨3 * q + 2, ?_⟩
      rw [g2, (by ring : 2 * (q + 1) + 1 = 2 * q + 3), pow_add, e]; ring
  · rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
    · exact ⟨3 * q, by rw [g0, e]⟩
    · refine ⟨3 * q + 1, ?_⟩
      rw [g1, pow_succ, e]; ring_nf

lemma S_infinite : (Set.ofPred S).Infinite :=
  Set.infinite_of_injective_forall_mem g_strictMono.injective g_mem

lemma nth_S : Nat.nth S = g := by
  funext n
  have hall : ∀ m : ℕ, m ∈ {m : ℕ | ∀ hf : (Set.ofPred S).Finite, m < hf.toFinset.card} :=
    fun m hf => absurd hf S_infinite
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn g ?_ ?_
    (g_strictMono.strictMonoOn _) (hall n)).symm
  · intro k hk
    obtain ⟨m, hm⟩ := g_surj k hk
    exact ⟨m, hall m, hm⟩
  · intro m _
    exact g_mem m

open PowerSeries in
theorem series_S :
    (PowerSeries.mk fun i => (Nat.nth S i : ℚ)) * (1 - 5 * X ^ 3 + 4 * X ^ 6) =
      2 + 5 * X + 8 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 := by
  rw [nth_S]
  ext n
  rcases lt_or_ge n 6 with hn | hn
  · have g0 : g 0 = 2 := rfl
    have g1 : g 1 = 5 := rfl
    have g2 : g 2 = 8 := rfl
    have g3 : g 3 = 11 := rfl
    have g4 : g 4 = 23 := rfl
    have g5 : g 5 = 32 := rfl
    interval_cases n <;>
      simp [mul_sub, mul_add, coeff_mul_X_pow', coeff_X_pow, ← map_ofNat (C (R := ℚ)),
        mul_left_comm _ (C _), g0, g1, g2, g3, g4, g5] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h : ((g (m + 6) : ℕ) : ℚ) + 4 * g m = 5 * g (m + 3) := by exact_mod_cast g_rec m
    simp [mul_sub, mul_add, coeff_mul_X_pow', coeff_X_pow, ← map_ofNat (C (R := ℚ)),
      mul_left_comm _ (C _)]
    linarith

theorem series_of_iff (P : ℕ → Prop) (h : ∀ k, P k ↔ S k) :
    (PowerSeries.mk fun i => (Nat.nth P i : ℚ)) * (1 - 5 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 6) =
      2 + 5 * PowerSeries.X + 8 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 - 8 * PowerSeries.X ^ 5 := by
  have hP : P = S := funext fun k => propext (h k)
  subst hP
  exact series_S

end OMA.A264613C

namespace OMA.A264613B

open OMA.A264613A OMA.S_oeis_a264613

lemma binom_eq : OMA.S_oeis_a264613.binom = OMA.A264613A.binom := rfl

lemma testBit_sub_two_pow : ∀ (i n : ℕ), n.testBit i = true →
    ∀ j, (n - 2 ^ i).testBit j = (n.testBit j && decide (j ≠ i)) := by
  intro i
  induction i with
  | zero =>
    intro n hn j
    have hodd : n % 2 = 1 := by
      have := hn; rw [Nat.testBit_zero] at this; simpa using this
    cases j with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      simp only [pow_zero, ne_eq, not_true_eq_false, decide_false, Bool.and_false]
      have : (n - 1) % 2 = 0 := by omega
      simp [this]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have : (n - 2 ^ 0) / 2 = n / 2 := by simp only [pow_zero]; omega
      rw [this]; simp
  | succ i ih =>
    intro n hn j
    have hge : 2 ^ (i + 1) ≤ n := Nat.ge_two_pow_of_testBit hn
    rw [Nat.testBit_succ] at hn
    have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    cases j with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have : (n - 2 ^ (i + 1)) % 2 = n % 2 := by rw [hp] at hge ⊢; omega
      rw [this]; simp
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have : (n - 2 ^ (i + 1)) / 2 = n / 2 - 2 ^ i := by rw [hp] at hge ⊢; omega
      rw [this, ih (n / 2) hn j]
      simp

lemma mem_bits (k t : ℕ) : t ∈ bits k ↔ 1 ≤ t ∧ k.testBit (t - 1) = true := by
  unfold bits
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 := Nat.ge_two_pow_of_testBit h.2
    have h2 := Nat.lt_two_pow_self (n := t - 1)
    omega

lemma pos_bits (k : ℕ) : Pos (bits k) := fun t ht => (mem_bits k t).1 ht |>.1

lemma bits_sub (k t : ℕ) (ht : t ∈ bits k) : bits (k - 2 ^ (t - 1)) = (bits k).erase t := by
  obtain ⟨ht1, htb⟩ := (mem_bits k t).1 ht
  ext s
  rw [mem_bits, Finset.mem_erase, mem_bits, testBit_sub_two_pow (t - 1) k htb (s - 1)]
  constructor
  · rintro ⟨hs, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, hs, h.1⟩
  · rintro ⟨hne, hs, h⟩
    refine ⟨hs, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h, by omega⟩

lemma D_expand (B : Finset ℕ) (x : ℚ) :
    D B x = (-1) ^ B.card + ∑ t ∈ B, D (B.erase t) t * OMA.A264613A.binom x t := by
  induction B using Finset.induction_on_max generalizing x with
  | empty => simp [D_empty]
  | insert a X hX ih =>
    have haX : a ∉ X := fun h => lt_irrefl a (hX a h)
    rw [D_insert hX, ih x, Finset.card_insert_of_notMem haX, Finset.sum_insert haX,
      Finset.erase_insert haX]
    have hsum : ∑ t ∈ X, D ((insert a X).erase t) t * OMA.A264613A.binom x t =
        -∑ t ∈ X, D (X.erase t) t * OMA.A264613A.binom x t := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t htX
      have hta : t ≠ a := fun h => haX (h ▸ htX)
      rw [Finset.erase_insert_of_ne (Ne.symm hta)]
      rw [D_insert (fun s hs => hX s (Finset.mem_of_mem_erase hs)), binom_nat_lt (hX t htX)]
      ring
    rw [hsum, pow_succ]
    ring

lemma Q_eq : ∀ f k : ℕ, ∀ x : ℚ, k + 1 ≤ f → Q f k x = D (bits k) x := by
  intro f
  induction f with
  | zero => intro k x h; omega
  | succ f ih =>
    intro k x hf
    rw [Q, D_expand (bits k) x, binom_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨ht1, htb⟩ := (mem_bits k t).1 ht
    have h1 := Nat.ge_two_pow_of_testBit htb
    have h2 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
    rw [ih (k - 2 ^ (t - 1)) t (by omega), bits_sub k t ht]

lemma isTerm_iff_D (k : ℕ) : IsTerm k ↔ D (bits k) (-1) = 0 := by
  unfold IsTerm P
  rw [Q_eq (k + 1) k (-1) le_rfl]

lemma bits_eq_iff (k : ℕ) (T : Finset ℕ) (hT : Pos T) :
    bits k = T ↔ ∀ i, k.testBit i = true ↔ (i + 1) ∈ T := by
  constructor
  · rintro rfl i
    rw [mem_bits]; simp
  · intro h
    ext s
    rw [mem_bits]
    constructor
    · rintro ⟨hs, hb⟩
      have := (h (s - 1)).1 hb
      rwa [show s - 1 + 1 = s by omega] at this
    · intro hs
      have hs1 := hT s hs
      refine ⟨hs1, (h (s - 1)).2 ?_⟩
      rwa [show s - 1 + 1 = s by omega]

lemma testBit_three_mul (a i : ℕ) : (3 * 2 ^ a - 1).testBit i = true ↔ i < a ∨ i = a + 1 := by
  have he : 3 * 2 ^ a - 1 = 2 ^ (a + 1) + (2 ^ a - 1) := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hlt : 2 ^ a - 1 < 2 ^ (a + 1) := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [pow_succ]; omega
  rw [he]
  rcases lt_trichotomy i (a + 1) with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h, Nat.testBit_two_pow_sub_one]
    simp; omega
  · subst h
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_two_pow_sub_one]
    simp
  · have hlt2 : 2 ^ (a + 1) + (2 ^ a - 1) < 2 ^ i := by
      have h3 : 2 ^ (a + 2) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      rw [pow_succ, pow_succ] at h3; rw [pow_succ]; omega
    rw [Nat.testBit_lt_two_pow hlt2]
    simp; omega

theorem isTerm_iff_S (k : ℕ) : IsTerm k ↔ OMA.A264613C.S k := by
  rw [isTerm_iff_D, D_neg_one_eq_zero_iff _ (pos_bits k)]
  unfold OMA.A264613C.S
  constructor
  · rintro (⟨m, hm, ⟨r, hr⟩, hb⟩ | ⟨a, ha, hb⟩)
    · left
      refine ⟨r - 1, ?_⟩
      have hb' := (bits_eq_iff k {m} (by intro s hs; simp at hs; omega)).1 hb
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_two_pow]
      have := hb' i
      simp only [Finset.mem_singleton] at this
      by_cases hi : i + 1 = m
      · have : k.testBit i = true := this.2 hi
        rw [this]; simp; omega
      · have : k.testBit i = false := by
          by_contra hc; simp at hc; exact hi (this.1 hc)
        rw [this]; simp; omega
    · right
      refine ⟨a, ha, ?_⟩
      have hb' := (bits_eq_iff k _ (by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_Icc] at hs; omega)).1 hb
      apply Nat.eq_of_testBit_eq
      intro i
      have h1 := hb' i
      have h2 := testBit_three_mul a i
      simp only [Finset.mem_insert, Finset.mem_Icc] at h1
      cases hk : k.testBit i <;> cases hc : (3 * 2 ^ a - 1).testBit i <;> simp_all <;> omega
  · rintro (⟨j, rfl⟩ | ⟨a, ha, rfl⟩)
    · left
      refine ⟨2 * j + 2, by omega, ⟨j + 1, by ring⟩, ?_⟩
      rw [bits_eq_iff _ _ (by intro s hs; simp at hs; omega)]
      intro i
      rw [Nat.testBit_two_pow]; simp; omega
    · right
      refine ⟨a, ha, ?_⟩
      rw [bits_eq_iff _ _ (by intro s hs; simp only [Finset.mem_insert, Finset.mem_Icc] at hs; omega)]
      intro i
      rw [testBit_three_mul]
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

theorem main_proof :
    (PowerSeries.mk fun i => (Nat.nth IsTerm i : ℚ)) *
      (1 - 5 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 6) =
      2 + 5 * PowerSeries.X + 8 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 -
        8 * PowerSeries.X ^ 5 :=
  OMA.A264613C.series_of_iff IsTerm isTerm_iff_S

end OMA.A264613B

theorem OMA.solution : type_of% @OMA.S_oeis_a264613.main := OMA.A264613B.main_proof
