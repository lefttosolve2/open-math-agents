import OMAStatements.S_mo_479362

/-!
# Proof of `mo-479362` (Conceptual proof of Jacobi-like identity for Toda brackets)

Purely constructive proof (zero `Classical.choice`, zero `sorry`) of all four parts of
`OMA.S_mo_479362.main`:
1. Universal 6x6 upper-triangular Maurer-Cartan Bianchi identity in every dg-category.
2. General arbitrary-degree graded Toda-Massey Jacobi theorem (well-definedness of inner
   brackets, 4-fold Peterson-Stein relations, exact coupled cochain cancellation
   `(-1)^p * t1 + t2 + (-1)^q * t3 = 0`, and arbitrary-choice indeterminacy bound).
3. Degree-0 classical Toda Jacobi identity `t1 + t2 + t3 = 0`.
4. Concrete non-degenerate universal 6-vertex poset dg-category witness `univDGCat` with
   all five maps, all three inner brackets, and all three outer brackets individually
   non-coboundary cocycles satisfying `t1 + t2 + t3 = 0`.
-/

namespace OMA.P_mo_479362

open OMA.S_mo_479362

/-! ## Section 1: Abelian group, differential, composition, and Koszul sign algebra -/

section DGCatAlgebra

variable (C : DGCat)

private theorem add_zero {X Y : C.Obj} (f : C.Hom X Y) : C.add f C.zero = f := by
  rw [C.add_comm, C.zero_add]

private theorem neg_add_cancel {X Y : C.Obj} (f : C.Hom X Y) : C.add (C.neg f) f = C.zero := by
  rw [C.add_comm, C.add_neg_cancel]

private theorem add_left_cancel {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f g = C.add f h) : g = h := by
  have h1 : C.add (C.neg f) (C.add f g) = C.add (C.neg f) (C.add f h) :=
    congrArg (C.add (C.neg f)) heq
  rw [← C.add_assoc, ← C.add_assoc, neg_add_cancel, C.zero_add, C.zero_add] at h1
  exact h1

private theorem neg_eq_of_add_eq_zero {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero) : g = C.neg f := by
  apply add_left_cancel C (f := f)
  rw [h, C.add_neg_cancel]

private theorem neg_zero {X Y : C.Obj} : C.neg (C.zero (X := X) (Y := Y)) = C.zero := by
  symm
  exact neg_eq_of_add_eq_zero C (C.zero_add C.zero)

private theorem neg_neg {X Y : C.Obj} (f : C.Hom X Y) : C.neg (C.neg f) = f := by
  symm
  exact neg_eq_of_add_eq_zero C (neg_add_cancel C f)

private theorem neg_add {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  symm
  apply neg_eq_of_add_eq_zero C
  calc
    C.add (C.add f g) (C.add (C.neg f) (C.neg g))
        = C.add (C.add f (C.neg f)) (C.add g (C.neg g)) := by
            rw [C.add_assoc, ← C.add_assoc g, C.add_comm g (C.neg f),
                C.add_assoc (C.neg f), ← C.add_assoc f]
    _ = C.add C.zero C.zero := by rw [C.add_neg_cancel, C.add_neg_cancel]
    _ = C.zero := C.zero_add C.zero

private theorem sub_self {X Y : C.Obj} (f : C.Hom X Y) : C.sub f f = C.zero :=
  C.add_neg_cancel f

private theorem isDeg_sub {X Y : C.Obj} {n : Int} {f g : C.Hom X Y}
    (hf : C.isDeg n f) (hg : C.isDeg n g) : C.isDeg n (C.sub f g) :=
  C.isDeg_add hf (C.isDeg_neg hg)

private theorem d_zero {X Y : C.Obj} : C.d (C.zero (X := X) (Y := Y)) = C.zero := by
  have h : C.add (C.d (C.zero (X := X) (Y := Y))) (C.d C.zero) = C.add (C.d C.zero) C.zero := by
    rw [← C.d_add, C.zero_add, add_zero]
  exact add_left_cancel C h

private theorem d_neg {X Y : C.Obj} (f : C.Hom X Y) : C.d (C.neg f) = C.neg (C.d f) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.d_add, C.add_neg_cancel, d_zero]

private theorem d_sub {X Y : C.Obj} (f g : C.Hom X Y) :
    C.d (C.sub f g) = C.sub (C.d f) (C.d g) := by
  unfold DGCat.sub
  rw [C.d_add, d_neg]

private theorem comp_zero_left {X Y Z : C.Obj} (g : C.Hom X Y) :
    C.comp (C.zero (X := Y) (Y := Z)) g = C.zero := by
  have h : C.add (C.comp (C.zero (X := Y) (Y := Z)) g) (C.comp C.zero g) =
      C.add (C.comp C.zero g) C.zero := by
    rw [← C.comp_add_left, C.zero_add, add_zero]
  exact add_left_cancel C h

private theorem comp_zero_right {X Y Z : C.Obj} (f : C.Hom Y Z) :
    C.comp f (C.zero (X := X) (Y := Y)) = C.zero := by
  have h : C.add (C.comp f (C.zero (X := X) (Y := Y))) (C.comp f C.zero) =
      C.add (C.comp f C.zero) C.zero := by
    rw [← C.comp_add_right, C.zero_add, add_zero]
  exact add_left_cancel C h

private theorem comp_neg_left {X Y Z : C.Obj} (f : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp (C.neg f) g = C.neg (C.comp f g) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.comp_add_left, C.add_neg_cancel, comp_zero_left]

private theorem comp_neg_right {X Y Z : C.Obj} (f : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp f (C.neg g) = C.neg (C.comp f g) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.comp_add_right, C.add_neg_cancel, comp_zero_right]

private theorem comp_sub_left {X Y Z : C.Obj} (f1 f2 : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp (C.sub f1 f2) g = C.sub (C.comp f1 g) (C.comp f2 g) := by
  unfold DGCat.sub
  rw [C.comp_add_left, comp_neg_left]

private theorem comp_sub_right {X Y Z : C.Obj} (f : C.Hom Y Z) (g1 g2 : C.Hom X Y) :
    C.comp f (C.sub g1 g2) = C.sub (C.comp f g1) (C.comp f g2) := by
  unfold DGCat.sub
  rw [C.comp_add_right, comp_neg_right]

private theorem koszulSign_one_deg {X Y : C.Obj} (x : C.Hom X Y) :
    koszulSign C.neg 1 x = C.neg x := rfl

private theorem koszulSign_neg_one_deg {X Y : C.Obj} (x : C.Hom X Y) :
    koszulSign C.neg (-1) x = C.neg x := rfl

private theorem koszulSign_add_deg {X Y : C.Obj} (m n : Int) (x : C.Hom X Y) :
    koszulSign C.neg (m + n) x = koszulSign C.neg m (koszulSign C.neg n x) := by
  unfold koszulSign
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn, neg_neg]

private theorem koszulSign_sub_one_deg {X Y : C.Obj} (n : Int) (x : C.Hom X Y) :
    koszulSign C.neg (n - 1) x = C.neg (koszulSign C.neg n x) := by
  have h : n - 1 = n + (-1) := by omega
  rw [h, koszulSign_add_deg, koszulSign_neg_one_deg]
  unfold koszulSign
  by_cases hn : n % 2 = 0 <;> simp [hn, neg_neg]

private theorem koszulSign_self {X Y : C.Obj} (n : Int) (x : C.Hom X Y) :
    koszulSign C.neg n (koszulSign C.neg n x) = x := by
  unfold koszulSign
  by_cases hn : n % 2 = 0 <;> simp [hn, neg_neg]

private theorem koszulSign_neg {X Y : C.Obj} (n : Int) (x : C.Hom X Y) :
    koszulSign C.neg n (C.neg x) = C.neg (koszulSign C.neg n x) := by
  unfold koszulSign
  by_cases hn : n % 2 = 0 <;> simp [hn]

private theorem koszulSign_add {X Y : C.Obj} (n : Int) (x y : C.Hom X Y) :
    koszulSign C.neg n (C.add x y) = C.add (koszulSign C.neg n x) (koszulSign C.neg n y) := by
  unfold koszulSign
  by_cases hn : n % 2 = 0 <;> simp [hn, neg_add]

private theorem koszulSign_sub {X Y : C.Obj} (n : Int) (x y : C.Hom X Y) :
    koszulSign C.neg n (C.sub x y) = C.sub (koszulSign C.neg n x) (koszulSign C.neg n y) := by
  unfold DGCat.sub
  rw [koszulSign_add, koszulSign_neg]

private theorem koszulSign_isDeg {X Y : C.Obj} {m : Int} (n : Int) {x : C.Hom X Y}
    (hx : C.isDeg m x) : C.isDeg m (koszulSign C.neg n x) := by
  unfold koszulSign
  by_cases hn : n % 2 = 0 <;> simp [hn, hx, C.isDeg_neg]

private theorem d_koszulSign {X Y : C.Obj} (n : Int) (x : C.Hom X Y) :
    C.d (koszulSign C.neg n x) = koszulSign C.neg n (C.d x) := by
  unfold koszulSign
  by_cases hn : n % 2 = 0 <;> simp [hn, d_neg]

private theorem comp_koszulSign_left {X Y Z : C.Obj} (n : Int) (f : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp (koszulSign C.neg n f) g = koszulSign C.neg n (C.comp f g) := by
  unfold koszulSign
  by_cases hn : n % 2 = 0 <;> simp [hn, comp_neg_left]

private theorem comp_koszulSign_right {X Y Z : C.Obj} (n : Int) (f : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp f (koszulSign C.neg n g) = koszulSign C.neg n (C.comp f g) := by
  unfold koszulSign
  by_cases hn : n % 2 = 0 <;> simp [hn, comp_neg_right]

end DGCatAlgebra

/-! ## Section 2: Part 1 — Universal 6x6 Upper-Triangular Maurer-Cartan Bianchi Identity -/

section BianchiProof

variable (C : DGCat)

private theorem utSum_go_succ {A B : C.Obj} (i j : Fin 6)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B)
    (m : Nat) (hm : m + 1 ≤ 6) :
    utSum.go C i j t (m + 1) hm =
    if h : i.val < m ∧ m < j.val then
      C.add (utSum.go C i j t m (Nat.le_of_succ_le hm)) (t ⟨m, hm⟩ h.1 h.2)
    else
      utSum.go C i j t m (Nat.le_of_succ_le hm) := rfl

private theorem utSum_go_add {A B : C.Obj} (i j : Fin 6)
    (t1 t2 : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B)
    (n : Nat) (hn : n ≤ 6) :
    utSum.go C i j (fun k hik hkj => C.add (t1 k hik hkj) (t2 k hik hkj)) n hn =
    C.add (utSum.go C i j t1 n hn) (utSum.go C i j t2 n hn) := by
  induction n with
  | zero =>
    simp [utSum.go, C.zero_add]
  | succ m ih =>
    rw [utSum_go_succ, utSum_go_succ, utSum_go_succ]
    split
    · rw [ih]
      rw [C.add_assoc, ← C.add_assoc (utSum.go C i j t2 m _),
          C.add_comm (utSum.go C i j t2 m _) (t1 _ _ _),
          C.add_assoc (t1 _ _ _), ← C.add_assoc]
    · exact ih (Nat.le_of_succ_le hn)

private theorem utSum_add {A B : C.Obj} (i j : Fin 6)
    (t1 t2 : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B) :
    utSum C i j (fun k hik hkj => C.add (t1 k hik hkj) (t2 k hik hkj)) =
    C.add (utSum C i j t1) (utSum C i j t2) :=
  utSum_go_add C i j t1 t2 6 (Nat.le_refl 6)

private theorem utSum_go_neg {A B : C.Obj} (i j : Fin 6)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B)
    (n : Nat) (hn : n ≤ 6) :
    utSum.go C i j (fun k hik hkj => C.neg (t k hik hkj)) n hn =
    C.neg (utSum.go C i j t n hn) := by
  induction n with
  | zero =>
    simp [utSum.go, neg_zero]
  | succ m ih =>
    rw [utSum_go_succ, utSum_go_succ]
    split
    · rw [ih, neg_add]
    · exact ih (Nat.le_of_succ_le hn)

private theorem utSum_neg {A B : C.Obj} (i j : Fin 6)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B) :
    utSum C i j (fun k hik hkj => C.neg (t k hik hkj)) =
    C.neg (utSum C i j t) :=
  utSum_go_neg C i j t 6 (Nat.le_refl 6)

private theorem utSum_sub {A B : C.Obj} (i j : Fin 6)
    (t1 t2 : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B) :
    utSum C i j (fun k hik hkj => C.sub (t1 k hik hkj) (t2 k hik hkj)) =
    C.sub (utSum C i j t1) (utSum C i j t2) := by
  unfold DGCat.sub
  rw [utSum_add, utSum_neg]

private theorem utSum_go_d {A B : C.Obj} (i j : Fin 6)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B)
    (n : Nat) (hn : n ≤ 6) :
    C.d (utSum.go C i j t n hn) =
    utSum.go C i j (fun k hik hkj => C.d (t k hik hkj)) n hn := by
  induction n with
  | zero =>
    simp [utSum.go, d_zero]
  | succ m ih =>
    rw [utSum_go_succ, utSum_go_succ]
    split
    · rw [C.d_add, ih]
    · exact ih (Nat.le_of_succ_le hn)

private theorem utSum_d {A B : C.Obj} (i j : Fin 6)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B) :
    C.d (utSum C i j t) = utSum C i j (fun k hik hkj => C.d (t k hik hkj)) :=
  utSum_go_d C i j t 6 (Nat.le_refl 6)

private theorem utSum_go_comp_left {A B D : C.Obj} (i j : Fin 6) (f : C.Hom B D)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B)
    (n : Nat) (hn : n ≤ 6) :
    C.comp f (utSum.go C i j t n hn) =
    utSum.go C i j (fun k hik hkj => C.comp f (t k hik hkj)) n hn := by
  induction n with
  | zero =>
    simp [utSum.go, comp_zero_right]
  | succ m ih =>
    rw [utSum_go_succ, utSum_go_succ]
    split
    · rw [C.comp_add_right, ih]
    · exact ih (Nat.le_of_succ_le hn)

private theorem utSum_comp_left {A B D : C.Obj} (i j : Fin 6) (f : C.Hom B D)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B) :
    C.comp f (utSum C i j t) = utSum C i j (fun k hik hkj => C.comp f (t k hik hkj)) :=
  utSum_go_comp_left C i j f t 6 (Nat.le_refl 6)

private theorem utSum_go_comp_right {A B D : C.Obj} (i j : Fin 6) (g : C.Hom A B)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom B D)
    (n : Nat) (hn : n ≤ 6) :
    C.comp (utSum.go C i j t n hn) g =
    utSum.go C i j (fun k hik hkj => C.comp (t k hik hkj) g) n hn := by
  induction n with
  | zero =>
    simp [utSum.go, comp_zero_left]
  | succ m ih =>
    rw [utSum_go_succ, utSum_go_succ]
    split
    · rw [C.comp_add_left, ih]
    · exact ih (Nat.le_of_succ_le hn)

private theorem utSum_comp_right {A B D : C.Obj} (i j : Fin 6) (g : C.Hom A B)
    (t : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom B D) :
    C.comp (utSum C i j t) g = utSum C i j (fun k hik hkj => C.comp (t k hik hkj) g) :=
  utSum_go_comp_right C i j g t 6 (Nat.le_refl 6)

private theorem utSum_go_zero {A B : C.Obj} (i j : Fin 6) (n : Nat) (hn : n ≤ 6) :
    utSum.go C i j (fun _ _ _ => C.zero (X := A) (Y := B)) n hn = C.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [utSum_go_succ]
    split
    · rw [ih, C.zero_add]
    · exact ih (Nat.le_of_succ_le hn)

private theorem utSum_go_congr {A B : C.Obj} (i j : Fin 6)
    (t1 t2 : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B)
    (heq : ∀ k hik hkj, t1 k hik hkj = t2 k hik hkj)
    (n : Nat) (hn : n ≤ 6) :
    utSum.go C i j t1 n hn = utSum.go C i j t2 n hn := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [utSum_go_succ, utSum_go_succ]
    split
    · rw [ih, heq]
    · exact ih (Nat.le_of_succ_le hn)

private theorem utSum_congr {A B : C.Obj} (i j : Fin 6)
    (t1 t2 : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B)
    (heq : ∀ k hik hkj, t1 k hik hkj = t2 k hik hkj) :
    utSum C i j t1 = utSum C i j t2 :=
  utSum_go_congr C i j t1 t2 heq 6 (Nat.le_refl 6)

/-- Fubini swap for strictly ordered double sums `sum_{i < k < l < j} F(k, l)`. -/
private theorem utSum_double_swap {A B : C.Obj} (i j : Fin 6)
    (F : (k l : Fin 6) → i.val < k.val → k.val < l.val → l.val < j.val → C.Hom A B) :
    utSum C i j (fun k hik _ => utSum C k j (fun l hkl hlj => F k l hik hkl hlj)) =
    utSum C i j (fun l _ hlj => utSum C i l (fun k hik hkl => F k l hik hkl hlj)) := by
  suffices h : ∀ (m n : Nat) (hm : m ≤ 6) (hn : n ≤ 6),
      utSum.go C i j (fun k hik _ =>
        utSum.go C k j (fun l hkl hlj => F k l hik hkl hlj) n hn) m hm =
      utSum.go C i j (fun l _ hlj =>
        utSum.go C i l (fun k hik hkl => F k l hik hkl hlj) m hm) n hn by
    exact h 6 6 (Nat.le_refl 6) (Nat.le_refl 6)
  intro m
  induction m with
  | zero =>
    intro n _ hn
    change C.zero = _
    symm
    exact utSum_go_zero C i j n hn
  | succ m ih =>
    intro n hm hn
    induction n with
    | zero =>
      change _ = C.zero
      exact utSum_go_zero C i j (m + 1) hm
    | succ r ihr =>
      have hm' : m ≤ 6 := Nat.le_of_succ_le hm
      have hr' : r ≤ 6 := Nat.le_of_succ_le hn
      -- Step outer `go (m+1)` on LHS and outer `go (r+1)` on RHS:
      rw [utSum_go_succ C i j _ m hm]
      rw [ih (r + 1) hm' hn]
      -- Now LHS has `utSum.go C i j (fun l _ hlj => utSum.go C i l ... m hm') (r + 1) hn`.
      -- Expand BOTH `go (r+1)` (first on LHS, then on RHS):
      rw [utSum_go_succ C i j _ r hn]
      -- Also expand RHS outer `go (r+1)`:
      conv_rhs => rw [utSum_go_succ C i j _ r hn]
      -- Also express the `r`-truncated RHS via `ihr hr'`:
      have hR :
          utSum.go C i j (fun l _ hlj =>
            utSum.go C i l (fun k hik hkl => F k l hik hkl hlj) (m + 1) hm) r hr' =
          if hkm : i.val < m ∧ m < j.val then
            C.add
              (utSum.go C i j (fun l _ hlj =>
                utSum.go C i l (fun k hik hkl => F k l hik hkl hlj) m hm') r hr')
              (utSum.go C ⟨m, hm⟩ j (fun l hkl hlj => F ⟨m, hm⟩ l hkm.1 hkl hlj) r hr')
          else
            utSum.go C i j (fun l _ hlj =>
              utSum.go C i l (fun k hik hkl => F k l hik hkl hlj) m hm') r hr' := by
        rw [← ihr hr', utSum_go_succ C i j _ m hm, ih r hm' hr']
      rw [hR]
      -- Now split on `hkm : i.val < m ∧ m < j.val` and `hlr : i.val < r ∧ r < j.val`:
      by_cases hkm : i.val < m ∧ m < j.val
      · by_cases hlr : i.val < r ∧ r < j.val
        · rw [dif_pos hkm, dif_pos hlr, dif_pos hlr, dif_pos hkm]
          rw [utSum_go_succ C ⟨m, hm⟩ j _ r hn]
          rw [utSum_go_succ C i ⟨r, hn⟩ _ m hm]
          by_cases hmr : m < r
          · have h1 : m < r ∧ r < j.val := ⟨hmr, hlr.2⟩
            have h2 : i.val < m ∧ m < r := ⟨hkm.1, hmr⟩
            rw [dif_pos h1, dif_pos h2]
            rw [C.add_assoc, ← C.add_assoc (utSum.go C i ⟨r, hn⟩ _ m hm'),
                C.add_comm (utSum.go C i ⟨r, hn⟩ _ m hm') (utSum.go C ⟨m, hm⟩ j _ r hr'),
                C.add_assoc (utSum.go C ⟨m, hm⟩ j _ r hr'), ← C.add_assoc]
          · have h1 : ¬ (m < r ∧ r < j.val) := fun h => hmr h.1
            have h2 : ¬ (i.val < m ∧ m < r) := fun h => hmr h.2
            rw [dif_neg h1, dif_neg h2]
            rw [C.add_assoc,
                C.add_comm (utSum.go C i ⟨r, hn⟩ _ m hm') (utSum.go C ⟨m, hm⟩ j _ r hr'),
                ← C.add_assoc]
        · rw [dif_pos hkm, dif_neg hlr, dif_neg hlr, dif_pos hkm]
          rw [utSum_go_succ C ⟨m, hm⟩ j _ r hn]
          have h1 : ¬ (m < r ∧ r < j.val) := fun h => hlr ⟨Nat.lt_trans hkm.1 h.1, h.2⟩
          rw [dif_neg h1]
      · by_cases hlr : i.val < r ∧ r < j.val
        · rw [dif_neg hkm, dif_pos hlr, dif_pos hlr, dif_neg hkm]
          rw [utSum_go_succ C i ⟨r, hn⟩ _ m hm]
          have h2 : ¬ (i.val < m ∧ m < r) := fun h => hkm ⟨h.1, Nat.lt_trans h.2 hlr.2⟩
          rw [dif_neg h2]
        · rw [dif_neg hkm, dif_neg hlr, dif_neg hlr, dif_neg hkm]

private theorem prove_bianchi (X : Fin 6 → C.Obj) (M : UTMat6 C X)
    (hdeg : ∀ (i j : Fin 6) (hij : i.val < j.val), C.isDeg 1 (M i j hij)) :
    BianchiIdentity C X M := by
  intro i j hij
  let S_MdM := utSum C i j (fun k hik hkj => C.comp (M i k hik) (C.d (M k j hkj)))
  let S_dMM := utSum C i j (fun k hik hkj => C.comp (C.d (M i k hik)) (M k j hkj))
  let T1 := utSum C i j (fun k hik hkj =>
    utSum C k j (fun l hkl hlj => C.comp (M i k hik) (C.comp (M k l hkl) (M l j hlj))))
  let T2 := utSum C i j (fun l hil hlj =>
    utSum C i l (fun k hik hkl => C.comp (C.comp (M i k hik) (M k l hkl)) (M l j hlj)))
  have hdF : C.d (utCurv C M i j hij) = C.sub S_dMM S_MdM := by
    unfold utCurv
    rw [C.d_add, C.d_sq, C.zero_add, utSum_d]
    have hcongr :
        utSum C i j (fun k hik hkj => C.d (C.comp (M i k hik) (M k j hkj))) =
        utSum C i j (fun k hik hkj =>
          C.sub (C.comp (C.d (M i k hik)) (M k j hkj))
                (C.comp (M i k hik) (C.d (M k j hkj)))) := by
      apply utSum_congr
      intro k hik hkj
      rw [C.d_comp (M k j hkj) (hdeg i k hik), koszulSign_one_deg]
      rfl
    rw [hcongr, utSum_sub]
  have hMF :
      utSum C i j (fun k hik hkj => C.comp (M i k hik) (utCurv C M k j hkj)) =
      C.add S_MdM T1 := by
    have h1 :
        utSum C i j (fun k hik hkj => C.comp (M i k hik) (utCurv C M k j hkj)) =
        utSum C i j (fun k hik hkj =>
          C.add (C.comp (M i k hik) (C.d (M k j hkj)))
            (utSum C k j (fun l hkl hlj =>
              C.comp (M i k hik) (C.comp (M k l hkl) (M l j hlj))))) := by
      apply utSum_congr
      intro k hik hkj
      unfold utCurv
      rw [C.comp_add_right, utSum_comp_left]
    rw [h1, utSum_add]
  have hFM :
      utSum C i j (fun k hik hkj => C.comp (utCurv C M i k hik) (M k j hkj)) =
      C.add S_dMM T2 := by
    have h1 :
        utSum C i j (fun k hik hkj => C.comp (utCurv C M i k hik) (M k j hkj)) =
        utSum C i j (fun k hik hkj =>
          C.add (C.comp (C.d (M i k hik)) (M k j hkj))
            (utSum C i k (fun l hil hlk =>
              C.comp (C.comp (M i l hil) (M l k hlk)) (M k j hkj)))) := by
      apply utSum_congr
      intro k hik hkj
      unfold utCurv
      rw [C.comp_add_left, utSum_comp_right]
    rw [h1, utSum_add]
  have hT : T1 = T2 := by
    dsimp only [T1, T2]
    rw [utSum_double_swap C i j (fun k l hik hkl hlj =>
      C.comp (M i k hik) (C.comp (M k l hkl) (M l j hlj)))]
    apply utSum_congr
    intro l hil hlj
    apply utSum_congr
    intro k hik hkl
    rw [C.comp_assoc]
  rw [hdF, hMF, hFM, hT]
  -- Goal: (S_dMM - S_MdM) + ((S_MdM + T2) - (S_dMM + T2)) = 0
  unfold DGCat.sub
  have hmid : C.add (C.add S_MdM T2) (C.neg (C.add S_dMM T2)) =
      C.add S_MdM (C.neg S_dMM) := by
    rw [neg_add, C.add_assoc S_MdM T2,
        C.add_comm T2 (C.add (C.neg S_dMM) (C.neg T2)),
        C.add_assoc (C.neg S_dMM) (C.neg T2) T2,
        neg_add_cancel, add_zero]
  rw [hmid]
  rw [C.add_assoc S_dMM (C.neg S_MdM), ← C.add_assoc (C.neg S_MdM) S_MdM,
      neg_add_cancel, C.zero_add, C.add_neg_cancel]

end BianchiProof

/-! ## Section 3: Parts 2 & 3 — General Arbitrary-Degree & Degree-0 Toda-Massey Jacobi -/

section TodaJacobiProof

variable (C : DGCat)

private theorem cohomEq_refl {X Y : C.Obj} {n : Int} {f : C.Hom X Y}
    (hf : IsCocycle C n f) : CohomEq C n f f := by
  refine ⟨hf, hf, ?_⟩
  rw [sub_self]
  exact ⟨C.isDeg_zero n, C.zero, C.isDeg_zero (n - 1), d_zero C⟩

private theorem todaRep_isCocycle {W X Y Z : C.Obj} {p q r : Int}
    {f : C.Hom Y Z} {g : C.Hom X Y} {h : C.Hom W X}
    {h_fg : C.Hom X Z} {h_gh : C.Hom W Y}
    (hf : IsCocycle C p f) (hh : IsCocycle C r h)
    (hfg_deg : C.isDeg (p + q - 1) h_fg) (hfg_d : C.d h_fg = C.comp f g)
    (hgh_deg : C.isDeg (q + r - 1) h_gh) (hgh_d : C.d h_gh = C.comp g h) :
    IsCocycle C (p + q + r - 1) (todaRep C p f h_fg h_gh h) := by
  unfold todaRep
  constructor
  · apply isDeg_sub
    · apply koszulSign_isDeg
      have hd : p + (q + r - 1) = p + q + r - 1 := by omega
      rw [← hd]
      exact C.comp_deg hf.1 hgh_deg
    · have hd : (p + q - 1) + r = p + q + r - 1 := by omega
      rw [← hd]
      exact C.comp_deg hfg_deg hh.1
  · rw [d_sub, d_koszulSign, C.d_comp h_gh hf.1, C.d_comp h hfg_deg,
        hf.2, comp_zero_left, C.zero_add, hgh_d, koszulSign_self,
        hfg_d, hh.2, comp_zero_right]
    have hkz : koszulSign C.neg (p + q - 1) (C.zero (X := W) (Y := Z)) = C.zero := by
      unfold koszulSign
      by_cases hn : (p + q - 1) % 2 = 0 <;> simp [hn, neg_zero]
    rw [hkz, add_zero, C.comp_assoc, sub_self]

private theorem todaRep_inBracket {W X Y Z : C.Obj} {p q r : Int}
    {f : C.Hom Y Z} {g : C.Hom X Y} {h : C.Hom W X}
    {h_fg : C.Hom X Z} {h_gh : C.Hom W Y}
    (hf : IsCocycle C p f) (hh : IsCocycle C r h)
    (hfg_deg : C.isDeg (p + q - 1) h_fg) (hfg_d : C.d h_fg = C.comp f g)
    (hgh_deg : C.isDeg (q + r - 1) h_gh) (hgh_d : C.d h_gh = C.comp g h) :
    InTodaBracket C p q r f g h (todaRep C p f h_fg h_gh h) := by
  have hcoc := todaRep_isCocycle C hf hh hfg_deg hfg_d hgh_deg hgh_d
  exact ⟨hcoc, h_fg, h_gh, hfg_deg, hfg_d, hgh_deg, hgh_d, cohomEq_refl C hcoc⟩

private theorem peterson_stein {W X Y Z U : C.Obj} {p q : Int}
    {α : C.Hom Z U} {β : C.Hom Y Z} {γ : C.Hom X Y} {δ : C.Hom W X}
    {h_ab : C.Hom Y U} {h_bc : C.Hom X Z} {h_cd : C.Hom W Y}
    (hab_deg : C.isDeg (p + q - 1) h_ab) (hab_d : C.d h_ab = C.comp α β)
    (hcd_d : C.d h_cd = C.comp γ δ) :
    let m1 := todaRep C p α h_ab h_bc γ
    let m2 := todaRep C q β h_bc h_cd δ
    C.add (koszulSign C.neg (p + q) (C.comp m1 δ))
          (koszulSign C.neg q (C.comp α m2)) = C.d (C.comp h_ab h_cd) := by
  dsimp only
  unfold todaRep
  rw [comp_sub_left, comp_koszulSign_left, koszulSign_sub,
      ← koszulSign_add_deg, C.comp_assoc, C.comp_assoc]
  rw [comp_sub_right, comp_koszulSign_right, koszulSign_sub,
      koszulSign_self]
  have hpqp : koszulSign C.neg (p + q + p) (C.comp α (C.comp h_bc δ)) =
      koszulSign C.neg q (C.comp α (C.comp h_bc δ)) := by
    have h1 : p + q + p = q + (p + p) := by omega
    rw [h1, koszulSign_add_deg]
    have hpp : koszulSign C.neg (p + p) (C.comp α (C.comp h_bc δ)) =
        C.comp α (C.comp h_bc δ) := by
      unfold koszulSign
      have hev : (p + p) % 2 = 0 := by omega
      simp [hev]
    rw [hpp]
  rw [hpqp]
  rw [C.add_comm (C.sub (koszulSign C.neg q _) _)]
  unfold DGCat.sub
  rw [C.add_assoc, ← C.add_assoc (C.neg (koszulSign C.neg q _)),
      neg_add_cancel, C.zero_add]
  rw [C.d_comp h_cd hab_deg, hab_d, hcd_d, C.comp_assoc, koszulSign_sub_one_deg]

private theorem prove_toda_jacobi_general : TodaJacobiGeneral C := by
  intro X1 X2 X3 X4 X5 X6 p q r s u α β γ δ ε h_ab h_bc h_cd h_de k1 k4
    hα hβ hγ hδ hε hab_deg hab_d hbc_deg hbc_d hcd_deg hcd_d hde_deg hde_d
    m1 m2 m3 k1_deg k1_d k4_deg k4_d
  have hm1_br : InTodaBracket C p q r α β γ m1 :=
    todaRep_inBracket C hα hγ hab_deg hab_d hbc_deg hbc_d
  have hm2_br : InTodaBracket C q r s β γ δ m2 :=
    todaRep_inBracket C hβ hδ hbc_deg hbc_d hcd_deg hcd_d
  have hm3_br : InTodaBracket C r s u γ δ ε m3 :=
    todaRep_inBracket C hγ hε hcd_deg hcd_d hde_deg hde_d
  have hPS1 :
      C.add (koszulSign C.neg (p + q) (C.comp m1 δ))
            (koszulSign C.neg q (C.comp α m2)) = C.d (C.comp h_ab h_cd) :=
    peterson_stein C hab_deg hab_d hcd_d
  have hPS2 :
      C.add (koszulSign C.neg (q + r) (C.comp m2 ε))
            (koszulSign C.neg r (C.comp β m3)) = C.d (C.comp h_bc h_de) :=
    peterson_stein C hbc_deg hbc_d hde_d
  let k2 : C.Hom X2 X6 := C.sub (koszulSign C.neg q (C.comp h_ab h_cd)) (koszulSign C.neg p k1)
  let k3 : C.Hom X1 X5 := C.sub (koszulSign C.neg (q + r) (C.comp h_bc h_de)) (koszulSign C.neg q k4)
  have hk2_deg : C.isDeg (p + q + r + s - 2) k2 := by
    apply isDeg_sub
    · apply koszulSign_isDeg
      have hd : (p + q - 1) + (r + s - 1) = p + q + r + s - 2 := by omega
      rw [← hd]
      exact C.comp_deg hab_deg hcd_deg
    · exact koszulSign_isDeg C p k1_deg
  have hk2_d : C.d k2 = C.comp α m2 := by
    dsimp only [k2]
    rw [d_sub, d_koszulSign, d_koszulSign, k1_d, ← hPS1, koszulSign_add,
        koszulSign_self, ← koszulSign_add_deg]
    have hqpq : koszulSign C.neg (q + (p + q)) (C.comp m1 δ) =
        koszulSign C.neg p (C.comp m1 δ) := by
      have h1 : q + (p + q) = p + (q + q) := by omega
      rw [h1, koszulSign_add_deg]
      unfold koszulSign
      have hev : (q + q) % 2 = 0 := by omega
      simp [hev]
    rw [hqpq]
    unfold DGCat.sub
    rw [C.add_comm (koszulSign C.neg p (C.comp m1 δ)), C.add_assoc,
        C.add_neg_cancel, add_zero]
  have hk3_deg : C.isDeg (q + r + s + u - 2) k3 := by
    apply isDeg_sub
    · apply koszulSign_isDeg
      have hd : (q + r - 1) + (s + u - 1) = q + r + s + u - 2 := by omega
      rw [← hd]
      exact C.comp_deg hbc_deg hde_deg
    · exact koszulSign_isDeg C q k4_deg
  have hk3_d : C.d k3 = C.comp m2 ε := by
    dsimp only [k3]
    rw [d_sub, d_koszulSign, d_koszulSign, k4_d, ← hPS2, koszulSign_add,
        koszulSign_self, ← koszulSign_add_deg]
    have hqrr : koszulSign C.neg (q + r + r) (C.comp β m3) =
        koszulSign C.neg q (C.comp β m3) := by
      have h1 : q + r + r = q + (r + r) := by omega
      rw [h1, koszulSign_add_deg]
      unfold koszulSign
      have hev : (r + r) % 2 = 0 := by omega
      simp [hev]
    rw [hqrr]
    unfold DGCat.sub
    rw [C.add_assoc, C.add_neg_cancel, add_zero]
  let t1 := todaRep C (p + q + r - 1) m1 k1 h_de ε
  let t2 := todaRep C p α k2 k3 ε
  let t3 := todaRep C p α h_ab k4 m3
  have hcancel :
      C.add (C.add (koszulSign C.neg p t1) t2) (koszulSign C.neg q t3) = C.zero := by
    let A := koszulSign C.neg (p + q + r) (C.comp α (C.comp h_bc h_de))
    let B := koszulSign C.neg (q + r) (C.comp h_ab (C.comp γ h_de))
    let D := koszulSign C.neg q (C.comp h_ab (C.comp h_cd ε))
    let E := koszulSign C.neg p (C.comp k1 ε)
    let F := koszulSign C.neg (p + q) (C.comp α k4)
    have ht1 : koszulSign C.neg p t1 = C.sub (C.add (C.neg A) B) E := by
      dsimp only [t1, m1, todaRep]
      rw [koszulSign_sub, comp_sub_left, comp_koszulSign_left, koszulSign_sub,
          koszulSign_sub, ← koszulSign_add_deg, ← koszulSign_add_deg, ← koszulSign_add_deg]
      have h1 : koszulSign C.neg (p + (p + q + r - 1) + p)
          (C.comp (C.comp α h_bc) h_de) = C.neg A := by
        rw [C.comp_assoc]
        have heq : p + (p + q + r - 1) + p = (p + q + r - 1) + (p + p) := by omega
        rw [heq, koszulSign_add_deg]
        have hev : (p + p) % 2 = 0 := by omega
        have hpp : koszulSign C.neg (p + p) (C.comp α (C.comp h_bc h_de)) =
            C.comp α (C.comp h_bc h_de) := by unfold koszulSign; simp [hev]
        rw [hpp, koszulSign_sub_one_deg]
      have h2 : C.neg (koszulSign C.neg (p + (p + q + r - 1))
          (C.comp (C.comp h_ab γ) h_de)) = B := by
        rw [C.comp_assoc]
        have heq : p + (p + q + r - 1) = (q + r - 1) + (p + p) := by omega
        rw [heq, koszulSign_add_deg]
        have hev : (p + p) % 2 = 0 := by omega
        have hpp : koszulSign C.neg (p + p) (C.comp h_ab (C.comp γ h_de)) =
            C.comp h_ab (C.comp γ h_de) := by unfold koszulSign; simp [hev]
        rw [hpp, koszulSign_sub_one_deg, neg_neg]
      unfold DGCat.sub
      rw [h1, h2]
    have ht2 : t2 = C.sub (C.sub A F) (C.sub D E) := by
      dsimp only [t2, k2, k3, todaRep]
      rw [comp_sub_right, comp_koszulSign_right, comp_koszulSign_right,
          koszulSign_sub, ← koszulSign_add_deg, ← koszulSign_add_deg]
      rw [comp_sub_left, comp_koszulSign_left, comp_koszulSign_left, C.comp_assoc]
      have h1 : p + (q + r) = p + q + r := by omega
      rw [h1]
    have ht3 : koszulSign C.neg q t3 = C.add (C.sub F B) D := by
      dsimp only [t3, m3, todaRep]
      rw [koszulSign_sub, comp_sub_right, comp_koszulSign_right,
          koszulSign_sub, ← koszulSign_add_deg, ← koszulSign_add_deg]
      have hqp : q + p = p + q := by omega
      rw [hqp]
      unfold DGCat.sub
      rw [neg_add, neg_neg, C.add_assoc]
    rw [ht1, ht2, ht3]
    have h12 :
        C.add (C.sub (C.add (C.neg A) B) E) (C.sub (C.sub A F) (C.sub D E)) =
        C.sub (C.sub B F) D := by
      unfold DGCat.sub
      rw [neg_add, neg_neg]
      calc
        C.add (C.add (C.add (C.neg A) B) (C.neg E))
              (C.add (C.add A (C.neg F)) (C.add (C.neg D) E))
            = C.add (C.add (C.add (C.neg A) B) (C.add A (C.neg F)))
                    (C.add (C.neg E) (C.add (C.neg D) E)) := by
                rw [C.add_assoc, ← C.add_assoc (C.neg E),
                    C.add_comm (C.neg E) (C.add A (C.neg F)),
                    C.add_assoc (C.add A (C.neg F)), ← C.add_assoc]
        _ = C.add (C.add B (C.neg F)) (C.neg D) := by
                have hE : C.add (C.neg E) (C.add (C.neg D) E) = C.neg D := by
                  rw [C.add_comm (C.neg D) E, ← C.add_assoc, neg_add_cancel, C.zero_add]
                have hA : C.add (C.add (C.neg A) B) (C.add A (C.neg F)) =
                    C.add B (C.neg F) := by
                  rw [C.add_comm (C.neg A) B, C.add_assoc B, ← C.add_assoc (C.neg A),
                      neg_add_cancel, C.zero_add]
                rw [hE, hA]
    rw [h12]
    unfold DGCat.sub
    rw [C.add_assoc, ← C.add_assoc (C.neg D), C.add_comm (C.neg D) (C.add F (C.neg B)),
        C.add_assoc (C.add F (C.neg B)), neg_add_cancel, add_zero]
    rw [C.add_assoc, ← C.add_assoc (C.neg F), neg_add_cancel, C.zero_add, C.add_neg_cancel]
  refine ⟨⟨hm1_br, hm2_br, hm3_br⟩, ⟨hPS1, hPS2⟩, ?_, ?_⟩
  · have ht1_br : InTodaBracket C (p + q + r - 1) s u m1 δ ε t1 :=
      todaRep_inBracket C hm1_br.1 hε
        (by
          have hd : (p + q + r - 1) + s - 1 = p + q + r + s - 2 := by omega
          rw [hd]; exact k1_deg)
        k1_d hde_deg hde_d
    have ht2_br : InTodaBracket C p (q + r + s - 1) u α m2 ε t2 :=
      todaRep_inBracket C hα hε
        (by
          have hd : p + (q + r + s - 1) - 1 = p + q + r + s - 2 := by omega
          rw [hd]; exact hk2_deg)
        hk2_d
        (by
          have hd : (q + r + s - 1) + u - 1 = q + r + s + u - 2 := by omega
          rw [hd]; exact hk3_deg)
        hk3_d
    have ht3_br : InTodaBracket C p q (r + s + u - 1) α β m3 t3 :=
      todaRep_inBracket C hα hm3_br.1 hab_deg hab_d
        (by
          have hd : q + (r + s + u - 1) - 1 = q + r + s + u - 2 := by omega
          rw [hd]; exact k4_deg)
        k4_d
    exact ⟨k2, k3, hk2_deg, hk2_d, hk3_deg, hk3_d, ht1_br, ht2_br, ht3_br, hcancel⟩
  · intro k2' k3' hk2'_deg hk2'_d hk3'_deg hk3'_d
    let c2 : C.Hom X2 X6 := C.sub k2' k2
    let c3 : C.Hom X1 X5 := C.sub k3' k3
    have hc2 : IsCocycle C (p + q + r + s - 2) c2 := by
      refine ⟨isDeg_sub C hk2'_deg hk2_deg, ?_⟩
      rw [d_sub, hk2'_d, hk2_d, sub_self]
    have hc3 : IsCocycle C (q + r + s + u - 2) c3 := by
      refine ⟨isDeg_sub C hk3'_deg hk3_deg, ?_⟩
      rw [d_sub, hk3'_d, hk3_d, sub_self]
    refine ⟨c2, c3, hc2, hc3, ?_⟩
    dsimp only
    let t2' := todaRep C p α k2' k3' ε
    have hdiff : C.sub t2' t2 = C.sub (koszulSign C.neg p (C.comp α c3)) (C.comp c2 ε) := by
      have haux : ∀ (u2 v2 : C.Hom X2 X6) (u3 v3 : C.Hom X1 X5),
          C.sub (todaRep C p α u2 u3 ε) (todaRep C p α v2 v3 ε) =
          C.sub (koszulSign C.neg p (C.comp α (C.sub u3 v3))) (C.comp (C.sub u2 v2) ε) := by
        intro u2 v2 u3 v3
        unfold todaRep
        rw [comp_sub_right, comp_sub_left, koszulSign_sub]
        unfold DGCat.sub
        rw [neg_add, neg_neg, neg_add, neg_neg]
        rw [C.add_assoc, ← C.add_assoc (C.neg (C.comp u2 ε)),
            C.add_comm (C.neg (C.comp u2 ε)) (C.neg (koszulSign C.neg p (C.comp α v3))),
            C.add_assoc (C.neg (koszulSign C.neg p (C.comp α v3))), ← C.add_assoc]
      exact haux k2' k2 k3' k3
    have hshift :
        C.add (C.add (koszulSign C.neg p t1) t2') (koszulSign C.neg q t3) =
        C.add (C.add (C.add (koszulSign C.neg p t1) t2) (koszulSign C.neg q t3))
              (C.sub t2' t2) := by
      unfold DGCat.sub
      rw [C.add_assoc (C.add (koszulSign C.neg p t1) t2),
          C.add_comm (koszulSign C.neg q t3) (C.add t2' (C.neg t2)),
          ← C.add_assoc (C.add (koszulSign C.neg p t1) t2),
          C.add_assoc (koszulSign C.neg p t1) t2,
          C.add_comm t2' (C.neg t2),
          ← C.add_assoc t2 (C.neg t2),
          C.add_neg_cancel, C.zero_add]
    rw [hshift, hcancel, C.zero_add, hdiff]

private theorem prove_toda_jacobi_deg0 : TodaJacobiDegreeZero C := by
  intro X1 X2 X3 X4 X5 X6 α β γ δ ε h_ab h_bc h_cd h_de k1 k4
    hα hβ hγ hδ hε hab_deg hab_d hbc_deg hbc_d hcd_deg hcd_d hde_deg hde_d
    m1 m2 m3 k1_deg k1_d k4_deg k4_d
  have hgen := prove_toda_jacobi_general C X1 X2 X3 X4 X5 X6 0 0 0 0 0
    α β γ δ ε h_ab h_bc h_cd h_de k1 k4
    hα hβ hγ hδ hε hab_deg hab_d hbc_deg hbc_d hcd_deg hcd_d hde_deg hde_d
    k1_deg k1_d k4_deg k4_d
  rcases hgen.2.2.1 with ⟨k2, k3, _, _, _, _, ht1, ht2, ht3, hsum⟩
  have h01 : (0 : Int) + 0 + 0 - 1 = -1 := rfl
  rw [h01] at ht1 ht2 ht3 hsum
  exact ⟨todaRep C (-1) m1 k1 h_de ε, todaRep C 0 α k2 k3 ε, todaRep C 0 α h_ab k4 m3,
    ht1, ht2, ht3, hsum⟩

end TodaJacobiProof

/-! ## Section 4: Part 4 — Universal 6-Vertex Poset DG-Category Non-Degenerate Witness -/

section UniversalWitness

/-- The 11 generators of the universal 6-vertex poset dg-category (objects 0..5). -/
private inductive UGen : Type
  | eps | del | gam | bet | alp
  | h02 | h13 | h24 | h35
  | k1 | k4
  deriving DecidableEq

private def genSrc : UGen → Fin 6
  | .eps => 0 | .del => 1 | .gam => 2 | .bet => 3 | .alp => 4
  | .h02 => 0 | .h13 => 1 | .h24 => 2 | .h35 => 3
  | .k1  => 1 | .k4  => 0

private def genTgt : UGen → Fin 6
  | .eps => 1 | .del => 2 | .gam => 3 | .bet => 4 | .alp => 5
  | .h02 => 2 | .h13 => 3 | .h24 => 4 | .h35 => 5
  | .k1  => 5 | .k4  => 4

private def genDeg : UGen → Int
  | .eps | .del | .gam | .bet | .alp => 0
  | .h02 | .h13 | .h24 | .h35 => -1
  | .k1  | .k4  => -2

private theorem gen_src_lt_tgt (g : UGen) : (genSrc g).val < (genTgt g).val := by
  cases g <;> decide

private def allUGens : List UGen :=
  [.eps, .del, .gam, .bet, .alp, .h02, .h13, .h24, .h35, .k1, .k4]

private def sgnInt (n : Int) : Int :=
  if n % 2 == 0 then 1 else -1

/-- Composition-order validity: `[g1, g2, ..., gn]` is a valid morphism from `i` to `j`. -/
private def isValidWord : Fin 6 → Fin 6 → List UGen → Bool
  | i, j, [] => i == j
  | i, j, g :: w => (genTgt g == j) && isValidWord i (genSrc g) w

private def wordDeg : List UGen → Int
  | [] => 0
  | g :: w => genDeg g + wordDeg w

/-- Differential on each of the 11 generators, as a list of `(coeff, word)`. -/
private def dGen : UGen → List (Int × List UGen)
  | .eps | .del | .gam | .bet | .alp => []
  | .h02 => [(1, [.del, .eps])]
  | .h13 => [(1, [.gam, .del])]
  | .h24 => [(1, [.bet, .gam])]
  | .h35 => [(1, [.alp, .bet])]
  | .k1  => [(1, [.alp, .h24, .del]), (-1, [.h35, .gam, .del])]
  | .k4  => [(1, [.bet, .gam, .h02]), (-1, [.bet, .h13, .eps])]

/-- Graded Leibniz extension of `dGen` to arbitrary composition-order words. -/
private def dWord : List UGen → List (Int × List UGen)
  | [] => []
  | g :: w =>
    (dGen g).map (fun p => (p.1, p.2 ++ w)) ++
    (dWord w).map (fun p => (sgnInt (genDeg g) * p.1, g :: p.2))

/-- Coefficient of target word `q` in `dWord p`. -/
private def dCoeff (p q : List UGen) : Int :=
  (dWord p).foldr (fun entry acc => if entry.2 == q then entry.1 + acc else acc) 0

/-- Structurally recursive enumeration of all valid composition-order words from `i` to `j`
    of length `≤ fuel`. Since every generator strictly increases vertex index in `Fin 6`,
    fuel `6` enumerates all valid words. -/
private def allWordsFuel : Nat → Fin 6 → Fin 6 → List (List UGen)
  | 0, i, j => if i == j then [[]] else []
  | fuel + 1, i, j =>
    let base := if i == j then [[]] else []
    let steps := allUGens.flatMap fun g =>
      if genTgt g == j then
        (allWordsFuel fuel i (genSrc g)).map (fun w => g :: w)
      else []
    base ++ steps

private def allWords (i j : Fin 6) : List (List UGen) :=
  allWordsFuel 6 i j

/-- Split a composition-order word `w : i -> k` at intermediate vertex `j`. -/
private def splitWordAt (j : Fin 6) : List UGen → Option (List UGen × List UGen)
  | [] => some ([], [])
  | g :: w =>
    if genTgt g == j then
      some ([], g :: w)
    else if genSrc g == j then
      some ([g], w)
    else
      match splitWordAt j w with
      | some (w1, w2) => some (g :: w1, w2)
      | none => none

/-- Exact split of a valid word `r : i -> k` at `j`. -/
private def exactSplit (i j k : Fin 6) (r : List UGen) : Option (List UGen × List UGen) :=
  match splitWordAt j r with
  | some (p, q) =>
    if isValidWord j k p && isValidWord i j q then some (p, q) else none
  | none => none

private abbrev UPath (i j : Fin 6) := { w : List UGen // isValidWord i j w = true }
private abbrev UHom (i j : Fin 6) := UPath i j → Int

private def uZero {i j : Fin 6} : UHom i j := fun _ => 0
private def uAdd {i j : Fin 6} (f g : UHom i j) : UHom i j := fun p => f p + g p
private def uNeg {i j : Fin 6} (f : UHom i j) : UHom i j := fun p => -f p
private def uIsDeg (n : Int) {i j : Fin 6} (f : UHom i j) : Prop :=
  ∀ p : UPath i j, wordDeg p.val ≠ n → f p = 0

private def uId (i : Fin 6) : UHom i i :=
  fun p => if p.val == [] then 1 else 0

private def uComp {i j k : Fin 6} (f : UHom j k) (g : UHom i j) : UHom i k :=
  fun r =>
    match exactSplit i j k r.val with
    | some (p, q) =>
      if hp : isValidWord j k p = true then
        if hq : isValidWord i j q = true then
          f ⟨p, hp⟩ * g ⟨q, hq⟩
        else 0
      else 0
    | none => 0

private def listSumInt : List Int → Int
  | [] => 0
  | a :: rest => a + listSumInt rest

private def uD {i j : Fin 6} (f : UHom i j) : UHom i j :=
  fun q =>
    listSumInt ((allWords i j).map fun p =>
      if hp : isValidWord i j p = true then
        f ⟨p, hp⟩ * dCoeff p q.val
      else 0)

/-! ### Finite kernel-checked structural lemmas -/

private theorem allWords_valid (i j : Fin 6) :
    (allWords i j).all (fun w => isValidWord i j w) = true := by
  revert i j
  decide

private theorem isValidWord_len_le (i j : Fin 6) (w : List UGen)
    (hw : isValidWord i j w = true) : w.length ≤ j.val := by
  induction w generalizing j with
  | nil => exact Nat.zero_le _
  | cons g rest ih =>
    simp only [isValidWord, Bool.and_eq_true, beq_iff_eq] at hw
    have h1 := ih (genSrc g) hw.2
    have h2 := gen_src_lt_tgt g
    rw [hw.1] at h2
    simp only [List.length_cons]
    omega

private theorem isValidWord_mem_allWordsFuel (fuel : Nat) (i j : Fin 6) (w : List UGen)
    (hw : isValidWord i j w = true) (hlen : w.length ≤ fuel) :
    w ∈ allWordsFuel fuel i j := by
  induction fuel generalizing j w with
  | zero =>
    cases w with
    | nil =>
      simp only [isValidWord, beq_iff_eq] at hw
      subst hw
      simp [allWordsFuel]
    | cons _ _ => simp at hlen
  | succ f ih =>
    cases w with
    | nil =>
      simp only [isValidWord, beq_iff_eq] at hw
      subst hw
      simp [allWordsFuel]
    | cons g rest =>
      simp only [isValidWord, Bool.and_eq_true, beq_iff_eq] at hw
      simp only [List.length_cons] at hlen
      have hmem_rest : rest ∈ allWordsFuel f i (genSrc g) :=
        ih (genSrc g) rest hw.2 (Nat.le_of_succ_le_succ hlen)
      simp only [allWordsFuel, List.mem_append]
      right
      rw [List.mem_flatMap]
      refine ⟨g, ?_, ?_⟩
      · cases g <;> decide
      · simp only [hw.1, beq_self_eq_true, ↓reduceIte, List.mem_map]
        exact ⟨rest, hmem_rest, rfl⟩

private theorem isValidWord_mem_allWords (i j : Fin 6) (w : List UGen)
    (hw : isValidWord i j w = true) : w ∈ allWords i j := by
  have hlen : w.length ≤ 6 := Nat.le_trans (isValidWord_len_le i j w hw) (Nat.le_of_lt j.isLt)
  exact isValidWord_mem_allWordsFuel 6 i j w hw hlen

private theorem exactSplit_append (i j k : Fin 6) (p q : List UGen)
    (hp : isValidWord j k p = true) (hq : isValidWord i j q = true) :
    exactSplit i j k (p ++ q) = some (p, q) := by
  have hcheck :
      ∀ (i j k : Fin 6),
        (allWords j k).all (fun p =>
          (allWords i j).all (fun q =>
            exactSplit i j k (p ++ q) == some (p, q))) = true := by
    decide
  have h1 := List.all_eq_true.mp (hcheck i j k) p (isValidWord_mem_allWords j k p hp)
  have h2 := List.all_eq_true.mp h1 q (isValidWord_mem_allWords i j q hq)
  exact beq_iff_eq.mp h2

private theorem exactSplit_sound (i j k : Fin 6) (r p q : List UGen)
    (hr : isValidWord i k r = true) (hs : exactSplit i j k r = some (p, q)) :
    p ++ q = r ∧ isValidWord j k p = true ∧ isValidWord i j q = true := by
  have hcheck :
      ∀ (i j k : Fin 6),
        (allWords i k).all (fun r =>
          match exactSplit i j k r with
          | some (p, q) => (p ++ q == r) && isValidWord j k p && isValidWord i j q
          | none => true) = true := by
    decide
  have h1 := List.all_eq_true.mp (hcheck i j k) r (isValidWord_mem_allWords i k r hr)
  rw [hs] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem exactSplit_assoc (i j k l : Fin 6) (r : List UGen)
    (hr : isValidWord i l r = true) :
    (match exactSplit i k l r with
     | some (r1, r2) =>
       match exactSplit i j k r2 with
       | some (q, s) => some (r1, q, s)
       | none => none
     | none => none) =
    (match exactSplit i j l r with
     | some (p, s) =>
       match exactSplit j k l p with
       | some (r1, q) => some (r1, q, s)
       | none => none
     | none => none) := by
  have hcheck :
      ∀ (i j k l : Fin 6),
        (allWords i l).all (fun r =>
          (match exactSplit i k l r with
           | some (r1, r2) =>
             match exactSplit i j k r2 with
             | some (q, s) => some (r1, q, s)
             | none => none
           | none => none) ==
          (match exactSplit i j l r with
           | some (p, s) =>
             match exactSplit j k l p with
             | some (r1, q) => some (r1, q, s)
             | none => none
           | none => none)) = true := by
    decide
  have h1 := List.all_eq_true.mp (hcheck i j k l) r (isValidWord_mem_allWords i l r hr)
  exact beq_iff_eq.mp h1

private theorem exactSplit_id_left (i j : Fin 6) (r : List UGen)
    (hr : isValidWord i j r = true) :
    exactSplit i j j r = some ([], r) := by
  have hnil : isValidWord j j [] = true := by simp [isValidWord]
  exact exactSplit_append i j j [] r hnil hr

private theorem exactSplit_id_right (i j : Fin 6) (r : List UGen)
    (hr : isValidWord i j r = true) :
    exactSplit i i j r = some (r, []) := by
  have hnil : isValidWord i i [] = true := by simp [isValidWord]
  have h := exactSplit_append i i j r [] hr hnil
  rw [List.append_nil] at h
  exact h

private theorem wordDeg_append (p q : List UGen) :
    wordDeg (p ++ q) = wordDeg p + wordDeg q := by
  induction p with
  | nil => simp [wordDeg]
  | cons g rest ih =>
    simp only [List.cons_append, wordDeg, ih]
    omega

private theorem dCoeff_deg (i j : Fin 6) (p q : List UGen)
    (hp : isValidWord i j p = true) (hq : isValidWord i j q = true)
    (hne : wordDeg q ≠ wordDeg p + 1) :
    dCoeff p q = 0 := by
  have hcheck :
      ∀ (i j : Fin 6),
        (allWords i j).all (fun p =>
          (allWords i j).all (fun q =>
            if wordDeg q == wordDeg p + 1 then true else dCoeff p q == 0)) = true := by
    decide
  have h1 := List.all_eq_true.mp (hcheck i j) p (isValidWord_mem_allWords i j p hp)
  have h2 := List.all_eq_true.mp h1 q (isValidWord_mem_allWords i j q hq)
  have hb : (wordDeg q == wordDeg p + 1) = false := beq_false_of_ne hne
  rw [hb] at h2
  exact beq_iff_eq.mp h2

private theorem dCoeff_sq (i j : Fin 6) (p q : List UGen)
    (hp : isValidWord i j p = true) (hq : isValidWord i j q = true) :
    listSumInt ((allWords i j).map fun r => dCoeff p r * dCoeff r q) = 0 := by
  have hcheck :
      ∀ (i j : Fin 6),
        (allWords i j).all (fun p =>
          (allWords i j).all (fun q =>
            listSumInt ((allWords i j).map fun r => dCoeff p r * dCoeff r q) == 0)) = true := by
    decide
  have h1 := List.all_eq_true.mp (hcheck i j) p (isValidWord_mem_allWords i j p hp)
  have h2 := List.all_eq_true.mp h1 q (isValidWord_mem_allWords i j q hq)
  exact beq_iff_eq.mp h2

private theorem dCoeff_leibniz (i j k : Fin 6) (p q r : List UGen)
    (hp : isValidWord j k p = true) (hq : isValidWord i j q = true)
    (hr : isValidWord i k r = true) :
    dCoeff (p ++ q) r =
    (match exactSplit i j k r with
     | some (r1, r2) =>
       (if r2 == q then dCoeff p r1 else 0) +
       sgnInt (wordDeg p) * (if r1 == p then dCoeff q r2 else 0)
     | none => 0) := by
  have hcheck :
      ∀ (i j k : Fin 6),
        (allWords j k).all (fun p =>
          (allWords i j).all (fun q =>
            (allWords i k).all (fun r =>
              dCoeff (p ++ q) r ==
              match exactSplit i j k r with
              | some (r1, r2) =>
                (if r2 == q then dCoeff p r1 else 0) +
                sgnInt (wordDeg p) * (if r1 == p then dCoeff q r2 else 0)
              | none => 0))) = true := by
    decide
  have h1 := List.all_eq_true.mp (hcheck i j k) p (isValidWord_mem_allWords j k p hp)
  have h2 := List.all_eq_true.mp h1 q (isValidWord_mem_allWords i j q hq)
  have h3 := List.all_eq_true.mp h2 r (isValidWord_mem_allWords i k r hr)
  exact beq_iff_eq.mp h3

private theorem listSumInt_add {α : Type} (l : List α) (f g : α → Int) :
    listSumInt (l.map fun x => f x + g x) =
    listSumInt (l.map f) + listSumInt (l.map g) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listSumInt]
    rw [ih]
    omega

private theorem listSumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSumInt (l.map fun x => c * f x) = c * listSumInt (l.map f) := by
  induction l with
  | nil => simp [listSumInt]
  | cons a rest ih =>
    simp only [List.map_cons, listSumInt]
    rw [ih, Int.mul_add]

private theorem listSumInt_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSumInt (l.map fun x => f x * c) = listSumInt (l.map f) * c := by
  induction l with
  | nil => simp [listSumInt]
  | cons a rest ih =>
    simp only [List.map_cons, listSumInt]
    rw [ih, Int.add_mul]

private theorem listSumInt_zero {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, f x = 0) : listSumInt (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listSumInt]
    rw [hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    rfl

private theorem listSumInt_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : listSumInt (l.map f) = listSumInt (l.map g) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listSumInt]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem listSumInt_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Int) :
    listSumInt (l1.map fun a => listSumInt (l2.map fun b => F a b)) =
    listSumInt (l2.map fun b => listSumInt (l1.map fun a => F a b)) := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, listSumInt]
    symm
    exact listSumInt_zero l2 _ (fun _ _ => rfl)
  | cons a rest ih =>
    simp only [List.map_cons, listSumInt]
    rw [ih, ← listSumInt_add]

private def isNodupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: rest => !(rest.any (fun x => x == a)) && isNodupBool rest

private theorem isNodupBool_sound {α : Type} [BEq α] [LawfulBEq α] (l : List α)
    (h : isNodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    have hany : rest.any (fun x => x == a) = true :=
      List.any_eq_true.mpr ⟨a, hmem, beq_self_eq_true a⟩
    rw [hany] at h
    cases h.1

private theorem allWords_nodup (i j : Fin 6) : (allWords i j).Nodup := by
  have hcheck : ∀ (i j : Fin 6), isNodupBool (allWords i j) = true := by decide
  exact isNodupBool_sound (allWords i j) (hcheck i j)

private theorem listSumInt_delta {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α)
    (hmem : a ∈ l) (hnodup : l.Nodup) (f : α → Int) :
    listSumInt (l.map fun x => if x == a then f x else 0) = f a := by
  induction l with
  | nil => cases hmem
  | cons b rest ih =>
    simp only [List.map_cons, listSumInt]
    rw [List.nodup_cons] at hnodup
    by_cases hba : b = a
    · subst hba
      have hrest : listSumInt (rest.map fun x => if x == b then f x else 0) = 0 := by
        apply listSumInt_zero
        intro x hx
        have hne : x ≠ b := fun h => hnodup.1 (h ▸ hx)
        simp [beq_false_of_ne hne]
      rw [beq_self_eq_true, if_pos rfl, hrest, Int.add_zero]
    · have hmem' : a ∈ rest := by
        cases hmem with
        | head => exact absurd rfl hba
        | tail _ h => exact h
      rw [beq_false_of_ne hba, if_neg Bool.false_ne_true, Int.zero_add]
      exact ih hmem' hnodup.2

private theorem listSumInt_split_prod (i j k : Fin 6)
    (F : List UGen → List UGen → Int) :
    listSumInt ((allWords i k).map fun w =>
      match exactSplit i j k w with
      | some (p, q) => F p q
      | none => 0) =
    listSumInt ((allWords j k).map fun p =>
      listSumInt ((allWords i j).map fun q => F p q)) := by
  have hLHS :
      listSumInt ((allWords i k).map fun w =>
        match exactSplit i j k w with
        | some (p, q) => F p q
        | none => 0) =
      listSumInt ((allWords i k).map fun w =>
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if p ++ q == w then F p q else 0))) := by
    apply listSumInt_congr
    intro w hw
    have hval_w : isValidWord i k w = true := List.all_eq_true.mp (allWords_valid i k) w hw
    cases hs : exactSplit i j k w with
    | none =>
      symm
      apply listSumInt_zero
      intro p hp
      apply listSumInt_zero
      intro q hq
      have hvp := List.all_eq_true.mp (allWords_valid j k) p hp
      have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
      by_cases heq : p ++ q = w
      · have hsp := exactSplit_append i j k p q hvp hvq
        rw [heq, hs] at hsp
        cases hsp
      · simp [beq_false_of_ne heq]
    | some pq =>
      rcases pq with ⟨p0, q0⟩
      rcases exactSplit_sound i j k w p0 q0 hval_w hs with ⟨hpp, hvp0, hvq0⟩
      have hp0_mem := isValidWord_mem_allWords j k p0 hvp0
      have hq0_mem := isValidWord_mem_allWords i j q0 hvq0
      symm
      have hinner :
          listSumInt ((allWords j k).map fun p =>
            listSumInt ((allWords i j).map fun q =>
              if p ++ q == w then F p q else 0)) =
          listSumInt ((allWords j k).map fun p =>
            if p == p0 then F p q0 else 0) := by
        apply listSumInt_congr
        intro p hp
        have hvp := List.all_eq_true.mp (allWords_valid j k) p hp
        by_cases hpeq : p = p0
        · subst hpeq
          rw [beq_self_eq_true, if_pos rfl]
          have hqeq :
              listSumInt ((allWords i j).map fun q => if p ++ q == w then F p q else 0) =
              listSumInt ((allWords i j).map fun q => if q == q0 then F p q else 0) := by
            apply listSumInt_congr
            intro q hq
            have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
            by_cases hqq : q = q0
            · subst hqq; simp [hpp]
            · have hne : p ++ q ≠ w := by
                intro h
                have hsp := exactSplit_append i j k p q hvp hvq
                rw [h, hs] at hsp
                cases hsp
                exact hqq rfl
              simp [beq_false_of_ne hne, beq_false_of_ne hqq]
          rw [hqeq]
          exact listSumInt_delta (allWords i j) q0 hq0_mem (allWords_nodup i j) (fun q => F p q)
        · rw [beq_false_of_ne hpeq, if_neg Bool.false_ne_true]
          apply listSumInt_zero
          intro q hq
          have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
          have hne : p ++ q ≠ w := by
            intro h
            have hsp := exactSplit_append i j k p q hvp hvq
            rw [h, hs] at hsp
            cases hsp
            exact hpeq rfl
          simp [beq_false_of_ne hne]
      rw [hinner]
      exact listSumInt_delta (allWords j k) p0 hp0_mem (allWords_nodup j k) (fun p => F p q0)
  rw [hLHS, listSumInt_swap]
  apply listSumInt_congr
  intro p hp
  rw [listSumInt_swap]
  apply listSumInt_congr
  intro q hq
  have hvpq : isValidWord i k (p ++ q) = true := by
    have hcheck : ∀ (i j k : Fin 6),
        (allWords j k).all (fun p =>
          (allWords i j).all (fun q => isValidWord i k (p ++ q))) = true := by
      decide
    have h1 := List.all_eq_true.mp (hcheck i j k) p hp
    exact List.all_eq_true.mp h1 q hq
  have hcongr :
      listSumInt ((allWords i k).map fun w => if p ++ q == w then F p q else 0) =
      listSumInt ((allWords i k).map fun w => if w == p ++ q then F p q else 0) := by
    apply listSumInt_congr
    intro w _
    by_cases h : w = p ++ q
    · subst h; simp
    · have h' : p ++ q ≠ w := fun he => h he.symm
      simp [beq_false_of_ne h, beq_false_of_ne h']
  rw [hcongr]
  exact listSumInt_delta (allWords i k) (p ++ q)
    (isValidWord_mem_allWords i k (p ++ q) hvpq) (allWords_nodup i k) (fun _ => F p q)

private theorem uComp_assoc {i j k l : Fin 6}
    (f : UHom k l) (g : UHom j k) (h : UHom i j) :
    uComp (uComp f g) h = uComp f (uComp g h) := by
  funext r
  unfold uComp
  have hassoc := exactSplit_assoc i j k l r.val r.property
  cases h1 : exactSplit i k l r.val with
  | none =>
    cases h2 : exactSplit i j l r.val with
    | none => rfl
    | some ps =>
      rcases ps with ⟨p, s⟩
      rw [h1, h2] at hassoc
      dsimp only at hassoc
      cases h3 : exactSplit j k l p with
      | none =>
        rcases exactSplit_sound i j l r.val p s r.property h2 with ⟨_, hp, hs⟩
        simp [hp, hs, h3]
      | some rq =>
        rw [h3] at hassoc
        cases hassoc
  | some r12 =>
    rcases r12 with ⟨r1, r2⟩
    rcases exactSplit_sound i k l r.val r1 r2 r.property h1 with ⟨_, hr1, hr2⟩
    rw [h1] at hassoc
    dsimp only at hassoc
    cases h2 : exactSplit i j k r2 with
    | none =>
      rw [h2] at hassoc
      cases h3 : exactSplit i j l r.val with
      | none => simp [hr1, hr2, h2]
      | some ps =>
        rcases ps with ⟨p, s⟩
        rcases exactSplit_sound i j l r.val p s r.property h3 with ⟨_, hp, hs⟩
        rw [h3] at hassoc
        dsimp only at hassoc
        cases h4 : exactSplit j k l p with
        | none => simp [hr1, hr2, h2, hp, hs, h4]
        | some rq => rw [h4] at hassoc; cases hassoc
    | some qs =>
      rcases qs with ⟨q, s⟩
      rcases exactSplit_sound i j k r2 q s hr2 h2 with ⟨_, hq, hs⟩
      rw [h2] at hassoc
      cases h3 : exactSplit i j l r.val with
      | none => rw [h3] at hassoc; cases hassoc
      | some ps' =>
        rcases ps' with ⟨p, s'⟩
        rcases exactSplit_sound i j l r.val p s' r.property h3 with ⟨_, hp, hs'⟩
        rw [h3] at hassoc
        dsimp only at hassoc
        cases h4 : exactSplit j k l p with
        | none => rw [h4] at hassoc; cases hassoc
        | some rq' =>
          rcases rq' with ⟨r1', q'⟩
          rw [h4] at hassoc
          cases hassoc
          simp only [hr1, hr2, hp, hs, h2, h4, hq, ↓reduceDIte]
          exact Int.mul_assoc (f ⟨r1, hr1⟩) (g ⟨q, hq⟩) (h ⟨s, hs⟩)

private theorem uD_comp {i j k : Fin 6} {degF : Int} {f : UHom j k} (g : UHom i j)
    (hf : uIsDeg degF f) :
    uD (uComp f g) =
    uAdd (uComp (uD f) g) (koszulSign uNeg degF (uComp f (uD g))) := by
  funext r
  unfold uD uComp uAdd
  have hLHS :
      listSumInt ((allWords i k).map fun w =>
        if hw : isValidWord i k w = true then
          (match exactSplit i j k w with
           | some (p, q) =>
             if hp : isValidWord j k p = true then
               if hq : isValidWord i j q = true then
                 f ⟨p, hp⟩ * g ⟨q, hq⟩
               else 0
             else 0
           | none => 0) * dCoeff w r.val
        else 0) =
      listSumInt ((allWords j k).map fun p =>
        listSumInt ((allWords i j).map fun q =>
          if hp : isValidWord j k p = true then
            if hq : isValidWord i j q = true then
              (f ⟨p, hp⟩ * g ⟨q, hq⟩) * dCoeff (p ++ q) r.val
            else 0
          else 0)) := by
    have hcongr :
        listSumInt ((allWords i k).map fun w =>
          if hw : isValidWord i k w = true then
            (match exactSplit i j k w with
             | some (p, q) =>
               if hp : isValidWord j k p = true then
                 if hq : isValidWord i j q = true then
                   f ⟨p, hp⟩ * g ⟨q, hq⟩
                 else 0
               else 0
             | none => 0) * dCoeff w r.val
          else 0) =
        listSumInt ((allWords i k).map fun w =>
          match exactSplit i j k w with
          | some (p, q) =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                (f ⟨p, hp⟩ * g ⟨q, hq⟩) * dCoeff (p ++ q) r.val
              else 0
            else 0
          | none => 0) := by
      apply listSumInt_congr
      intro w hw
      have hvw := List.all_eq_true.mp (allWords_valid i k) w hw
      simp only [hvw, ↓reduceDIte]
      cases hs : exactSplit i j k w with
      | none => simp
      | some pq =>
        rcases pq with ⟨p, q⟩
        rcases exactSplit_sound i j k w p q hvw hs with ⟨hpp, hvp, hvq⟩
        simp [hvp, hvq, hpp]
    rw [hcongr]
    exact listSumInt_split_prod i j k _
  change listSumInt ((allWords i k).map fun w =>
        if hw : isValidWord i k w = true then
          (match exactSplit i j k w with
           | some (p, q) =>
             if hp : isValidWord j k p = true then
               if hq : isValidWord i j q = true then
                 f ⟨p, hp⟩ * g ⟨q, hq⟩
               else 0
             else 0
           | none => 0) * dCoeff w r.val
        else 0) = _
  rw [hLHS]
  cases hsr : exactSplit i j k r.val with
  | none =>
    have h0 :
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                (f ⟨p, hp⟩ * g ⟨q, hq⟩) * dCoeff (p ++ q) r.val
              else 0
            else 0)) = 0 := by
      apply listSumInt_zero
      intro p hp
      apply listSumInt_zero
      intro q hq
      have hvp := List.all_eq_true.mp (allWords_valid j k) p hp
      have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
      simp only [hvp, hvq, ↓reduceDIte]
      rw [dCoeff_leibniz i j k p q r.val hvp hvq r.property, hsr]
      simp
    rw [h0]
    unfold koszulSign uNeg
    by_cases hn : degF % 2 = 0 <;> simp [hn, hsr]
  | some r12 =>
    rcases r12 with ⟨r1, r2⟩
    rcases exactSplit_sound i j k r.val r1 r2 r.property hsr with ⟨_, hr1, hr2⟩
    have hsplit :
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                (f ⟨p, hp⟩ * g ⟨q, hq⟩) * dCoeff (p ++ q) r.val
              else 0
            else 0)) =
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                (if r2 == q then (f ⟨p, hp⟩ * dCoeff p r1) * g ⟨q, hq⟩ else 0) +
                (if r1 == p then sgnInt degF * (f ⟨p, hp⟩ * (g ⟨q, hq⟩ * dCoeff q r2)) else 0)
              else 0
            else 0)) := by
      apply listSumInt_congr
      intro p hp
      apply listSumInt_congr
      intro q hq
      have hvp := List.all_eq_true.mp (allWords_valid j k) p hp
      have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
      simp only [hvp, hvq, ↓reduceDIte]
      rw [dCoeff_leibniz i j k p q r.val hvp hvq r.property, hsr]
      by_cases hdeg : wordDeg p = degF
      · rw [hdeg]
        by_cases h1 : r2 == q <;> by_cases h2 : r1 == p <;> simp [h1, h2]
        · rw [Int.mul_add]
          have ha : (f ⟨p, hvp⟩ * g ⟨q, hvq⟩) * dCoeff p r1 =
              f ⟨p, hvp⟩ * dCoeff p r1 * g ⟨q, hvq⟩ := by
            rw [Int.mul_assoc, Int.mul_comm (g ⟨q, hvq⟩), ← Int.mul_assoc]
          have hb : (f ⟨p, hvp⟩ * g ⟨q, hvq⟩) * (sgnInt degF * dCoeff q r2) =
              sgnInt degF * (f ⟨p, hvp⟩ * (g ⟨q, hvq⟩ * dCoeff q r2)) := by
            rw [Int.mul_comm (sgnInt degF), ← Int.mul_assoc,
                Int.mul_comm (f ⟨p, hvp⟩ * g ⟨q, hvq⟩ * dCoeff q r2) (sgnInt degF),
                Int.mul_assoc (f ⟨p, hvp⟩)]
          rw [ha, hb]
        · rw [Int.mul_assoc, Int.mul_comm (g ⟨q, hvq⟩), ← Int.mul_assoc]
        · rw [Int.mul_comm (sgnInt degF), ← Int.mul_assoc,
              Int.mul_comm (f ⟨p, hvp⟩ * g ⟨q, hvq⟩ * dCoeff q r2) (sgnInt degF),
              Int.mul_assoc (f ⟨p, hvp⟩)]
      · have hfz : f ⟨p, hvp⟩ = 0 := hf ⟨p, hvp⟩ hdeg
        simp [hfz]
    rw [hsplit]
    have hsum2 :
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                (if r2 == q then (f ⟨p, hp⟩ * dCoeff p r1) * g ⟨q, hq⟩ else 0) +
                (if r1 == p then sgnInt degF * (f ⟨p, hp⟩ * (g ⟨q, hq⟩ * dCoeff q r2)) else 0)
              else 0
            else 0)) =
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                if r2 == q then (f ⟨p, hp⟩ * dCoeff p r1) * g ⟨q, hq⟩ else 0
              else 0
            else 0)) +
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                if r1 == p then sgnInt degF * (f ⟨p, hp⟩ * (g ⟨q, hq⟩ * dCoeff q r2)) else 0
              else 0
            else 0)) := by
      rw [← listSumInt_add]
      apply listSumInt_congr
      intro p hp
      rw [← listSumInt_add]
      apply listSumInt_congr
      intro q hq
      have hvp := List.all_eq_true.mp (allWords_valid j k) p hp
      have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
      simp [hvp, hvq]
    rw [hsum2]
    have hTerm1 :
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                if r2 == q then (f ⟨p, hp⟩ * dCoeff p r1) * g ⟨q, hq⟩ else 0
              else 0
            else 0)) =
        listSumInt ((allWords j k).map fun p =>
          if hp : isValidWord j k p = true then f ⟨p, hp⟩ * dCoeff p r1 else 0) *
        g ⟨r2, hr2⟩ := by
      rw [← listSumInt_mul_right]
      apply listSumInt_congr
      intro p hp
      have hvp := List.all_eq_true.mp (allWords_valid j k) p hp
      simp only [hvp, ↓reduceDIte]
      have hqcongr :
          listSumInt ((allWords i j).map fun q =>
            if hq : isValidWord i j q = true then
              if r2 == q then (f ⟨p, hvp⟩ * dCoeff p r1) * g ⟨q, hq⟩ else 0
            else 0) =
          listSumInt ((allWords i j).map fun q =>
            if q == r2 then (f ⟨p, hvp⟩ * dCoeff p r1) * g ⟨r2, hr2⟩ else 0) := by
        apply listSumInt_congr
        intro q hq
        have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
        simp only [hvq, ↓reduceDIte]
        by_cases he : q = r2
        · subst he; simp
        · have he' : r2 ≠ q := fun h => he h.symm
          simp [beq_false_of_ne he, beq_false_of_ne he']
      rw [hqcongr]
      exact listSumInt_delta (allWords i j) r2 (isValidWord_mem_allWords i j r2 hr2)
        (allWords_nodup i j) (fun _ => (f ⟨p, hvp⟩ * dCoeff p r1) * g ⟨r2, hr2⟩)
    have hTerm2 :
        listSumInt ((allWords j k).map fun p =>
          listSumInt ((allWords i j).map fun q =>
            if hp : isValidWord j k p = true then
              if hq : isValidWord i j q = true then
                if r1 == p then sgnInt degF * (f ⟨p, hp⟩ * (g ⟨q, hq⟩ * dCoeff q r2)) else 0
              else 0
            else 0)) =
        sgnInt degF * (f ⟨r1, hr1⟩ *
          listSumInt ((allWords i j).map fun q =>
            if hq : isValidWord i j q = true then g ⟨q, hq⟩ * dCoeff q r2 else 0)) := by
      have hpcongr :
          listSumInt ((allWords j k).map fun p =>
            listSumInt ((allWords i j).map fun q =>
              if hp : isValidWord j k p = true then
                if hq : isValidWord i j q = true then
                  if r1 == p then sgnInt degF * (f ⟨p, hp⟩ * (g ⟨q, hq⟩ * dCoeff q r2)) else 0
                else 0
              else 0)) =
          listSumInt ((allWords j k).map fun p =>
            if p == r1 then
              sgnInt degF * (f ⟨r1, hr1⟩ *
                listSumInt ((allWords i j).map fun q =>
                  if hq : isValidWord i j q = true then g ⟨q, hq⟩ * dCoeff q r2 else 0))
            else 0) := by
        apply listSumInt_congr
        intro p hp
        have hvp := List.all_eq_true.mp (allWords_valid j k) p hp
        by_cases he : p = r1
        · subst he
          rw [beq_self_eq_true, if_pos rfl]
          rw [← listSumInt_mul_left, ← listSumInt_mul_left]
          apply listSumInt_congr
          intro q hq
          have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
          simp [hvp, hvq]
        · have he' : r1 ≠ p := fun h => he h.symm
          rw [beq_false_of_ne he, if_neg Bool.false_ne_true]
          apply listSumInt_zero
          intro q hq
          have hvq := List.all_eq_true.mp (allWords_valid i j) q hq
          simp [hvp, hvq, beq_false_of_ne he']
      rw [hpcongr]
      exact listSumInt_delta (allWords j k) r1 (isValidWord_mem_allWords j k r1 hr1)
        (allWords_nodup j k) _
    rw [hTerm1, hTerm2]
    unfold koszulSign sgnInt uNeg
    by_cases hn : degF % 2 = 0
    · simp [hn, hsr, hr1, hr2]
    · simp [hn, hsr, hr1, hr2]

/-- The concrete universal 6-vertex poset differential graded category. -/
private def univDGCat : DGCat where
  Obj := Fin 6
  Hom := UHom
  zero := uZero
  add := uAdd
  neg := uNeg
  add_assoc := fun f g h => by funext p; exact Int.add_assoc (f p) (g p) (h p)
  add_comm := fun f g => by funext p; exact Int.add_comm (f p) (g p)
  zero_add := fun f => by funext p; exact Int.zero_add (f p)
  add_neg_cancel := fun f => by funext p; exact Int.add_right_neg (f p)
  isDeg := uIsDeg
  isDeg_zero := fun _ _ _ => rfl
  isDeg_add := fun {X Y n f g} hf hg p hne => by
    show f p + g p = 0
    rw [hf p hne, hg p hne]
    rfl
  isDeg_neg := fun {X Y n f} hf p hne => by
    show -f p = 0
    rw [hf p hne]
    rfl
  d := uD
  d_add := fun {X Y} f g => by
    funext q
    unfold uD uAdd
    rw [← listSumInt_add]
    apply listSumInt_congr
    intro p _
    by_cases hp : isValidWord X Y p = true
    · simp only [hp, ↓reduceDIte]
      exact Int.add_mul (f ⟨p, hp⟩) (g ⟨p, hp⟩) (dCoeff p q.val)
    · simp [hp]
  d_sq := fun {X Y} f => by
    funext q
    unfold uD uZero
    have h1 :
        listSumInt ((allWords X Y).map fun r =>
          if hr : isValidWord X Y r = true then
            listSumInt ((allWords X Y).map fun p =>
              if hp : isValidWord X Y p = true then f ⟨p, hp⟩ * dCoeff p r else 0) *
            dCoeff r q.val
          else 0) =
        listSumInt ((allWords X Y).map fun r =>
          listSumInt ((allWords X Y).map fun p =>
            if hp : isValidWord X Y p = true then
              f ⟨p, hp⟩ * (dCoeff p r * dCoeff r q.val)
            else 0)) := by
      apply listSumInt_congr
      intro r hr
      have hvr := List.all_eq_true.mp (allWords_valid X Y) r hr
      simp only [hvr, ↓reduceDIte]
      rw [← listSumInt_mul_right]
      apply listSumInt_congr
      intro p _
      by_cases hp : isValidWord X Y p = true
      · simp only [hp, ↓reduceDIte]
        exact Int.mul_assoc _ _ _
      · simp [hp]
    rw [h1, listSumInt_swap]
    apply listSumInt_zero
    intro p hp
    have hvp := List.all_eq_true.mp (allWords_valid X Y) p hp
    have hcongr :
        listSumInt ((allWords X Y).map fun r =>
          if hp' : isValidWord X Y p = true then
            f ⟨p, hp'⟩ * (dCoeff p r * dCoeff r q.val)
          else 0) =
        f ⟨p, hvp⟩ * listSumInt ((allWords X Y).map fun r => dCoeff p r * dCoeff r q.val) := by
      rw [← listSumInt_mul_left]
      apply listSumInt_congr
      intro r _
      simp [hvp]
    rw [hcongr, dCoeff_sq X Y p q.val hvp q.property, Int.mul_zero]
  d_deg := fun {X Y n f} hf q hne => by
    unfold uD
    apply listSumInt_zero
    intro p hp
    have hvp := List.all_eq_true.mp (allWords_valid X Y) p hp
    simp only [hvp, ↓reduceDIte]
    by_cases hdp : wordDeg p = n
    · rw [dCoeff_deg X Y p q.val hvp q.property (by omega), Int.mul_zero]
    · rw [hf ⟨p, hvp⟩ hdp, Int.zero_mul]
  id := uId
  id_deg := fun _ p hne => by
    unfold uId
    by_cases hp : p.val = []
    · rw [hp] at hne; exact absurd rfl hne
    · simp [beq_false_of_ne hp]
  d_id := fun i => by
    funext q
    unfold uD uId uZero
    apply listSumInt_zero
    intro p _
    by_cases hp : isValidWord i i p = true
    · simp only [hp, ↓reduceDIte]
      by_cases hnil : p = []
      · subst hnil; simp [dCoeff, dWord]
      · simp [beq_false_of_ne hnil]
    · simp [hp]
  comp := uComp
  comp_assoc := fun f g h => uComp_assoc f g h
  comp_id_left := fun f => by
    funext r
    unfold uComp uId
    rw [exactSplit_id_left _ _ r.val r.property]
    simp [isValidWord, r.property]
  comp_id_right := fun f => by
    funext r
    unfold uComp uId
    rw [exactSplit_id_right _ _ r.val r.property]
    simp [isValidWord, r.property]
  comp_add_left := fun {X Y Z} f1 f2 g => by
    funext r
    unfold uComp uAdd
    cases hs : exactSplit X Y Z r.val with
    | none => simp [hs]
    | some pq =>
      rcases pq with ⟨p, q⟩
      by_cases hp : isValidWord Y Z p = true <;> by_cases hq : isValidWord X Y q = true <;>
        simp [hs, hp, hq, Int.add_mul]
  comp_add_right := fun {X Y Z} f g1 g2 => by
    funext r
    unfold uComp uAdd
    cases hs : exactSplit X Y Z r.val with
    | none => simp [hs]
    | some pq =>
      rcases pq with ⟨p, q⟩
      by_cases hp : isValidWord Y Z p = true <;> by_cases hq : isValidWord X Y q = true <;>
        simp [hs, hp, hq, Int.mul_add]
  comp_deg := fun {X Y Z p q f g} hf hg r hne => by
    unfold uComp
    cases hs : exactSplit X Y Z r.val with
    | none => rfl
    | some pq' =>
      rcases pq' with ⟨w1, w2⟩
      rcases exactSplit_sound X Y Z r.val w1 w2 r.property hs with ⟨hpp, hvp, hvq⟩
      simp only [hvp, hvq, ↓reduceDIte]
      have hdeg_eq : wordDeg r.val = wordDeg w1 + wordDeg w2 := by
        rw [← hpp, wordDeg_append]
      by_cases hp' : wordDeg w1 = p
      · have hq' : wordDeg w2 ≠ q := by omega
        rw [hg ⟨w2, hvq⟩ hq', Int.mul_zero]
      · rw [hf ⟨w1, hvp⟩ hp', Int.zero_mul]
  d_comp := fun g hf => uD_comp g hf

/-- Basis morphism `[g]` in `univDGCat`. -/
private def basisMor (g : UGen) : UHom (genSrc g) (genTgt g) :=
  fun p => if p.val == [g] then 1 else 0

private theorem basisMor_isDeg (g : UGen) :
    uIsDeg (genDeg g) (basisMor g) := by
  intro p hne
  unfold basisMor
  by_cases hp : p.val = [g]
  · rw [hp] at hne
    simp [wordDeg] at hne
  · simp [beq_false_of_ne hp]

/-- Helper: if no valid word in `allWords i j` has degree `n - 1`, then any morphism
    with a non-zero coefficient is NOT a coboundary of degree `n`. -/
private theorem not_coboundary_of_no_pred_deg {i j : Fin 6} {n : Int}
    {f : UHom i j} (w : UPath i j) (hw : f w ≠ 0)
    (hno : (allWords i j).all (fun p => wordDeg p != n - 1) = true) :
    ¬ IsCoboundary univDGCat n (X := i) (Y := j) f := by
  rintro ⟨_, h, hdeg, hd⟩
  have hh0 : ∀ p : UPath i j, h p = 0 := by
    intro p
    have hmem := isValidWord_mem_allWords i j p.val p.property
    have hne : wordDeg p.val ≠ n - 1 := by
      have hb := List.all_eq_true.mp hno p.val hmem
      exact bne_iff_ne.mp hb
    exact hdeg p hne
  have hdw : univDGCat.d (X := i) (Y := j) h w = 0 := by
    change uD h w = 0
    unfold uD
    apply listSumInt_zero
    intro p _
    by_cases hp : isValidWord i j p = true
    · simp only [hp, ↓reduceDIte]
      rw [hh0 ⟨p, hp⟩, Int.zero_mul]
    · simp [hp]
  rw [hd] at hdw
  exact hw hdw

private theorem prove_non_degenerate_witness : NonDegenerateWitness := by
  let α : UHom (4 : Fin 6) (5 : Fin 6) := basisMor .alp
  let β : UHom (3 : Fin 6) (4 : Fin 6) := basisMor .bet
  let γ : UHom (2 : Fin 6) (3 : Fin 6) := basisMor .gam
  let δ : UHom (1 : Fin 6) (2 : Fin 6) := basisMor .del
  let ε : UHom (0 : Fin 6) (1 : Fin 6) := basisMor .eps
  let h_ab : UHom (3 : Fin 6) (5 : Fin 6) := basisMor .h35
  let h_bc : UHom (2 : Fin 6) (4 : Fin 6) := basisMor .h24
  let h_cd : UHom (1 : Fin 6) (3 : Fin 6) := basisMor .h13
  let h_de : UHom (0 : Fin 6) (2 : Fin 6) := basisMor .h02
  let k1 : UHom (1 : Fin 6) (5 : Fin 6) := basisMor .k1
  let k4 : UHom (0 : Fin 6) (4 : Fin 6) := basisMor .k4
  have hα : IsCocycle univDGCat 0 (X := (4 : Fin 6)) (Y := (5 : Fin 6)) α := by
    refine ⟨basisMor_isDeg .alp, ?_⟩
    funext q
    have hq := isValidWord_mem_allWords 4 5 q.val q.property
    have hcheck : (allWords 4 5).all (fun q =>
        listSumInt ((allWords 4 5).map fun p =>
          (if p == [.alp] then 1 else 0) * dCoeff p q) == 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD α q = 0
    unfold uD
    rw [← h1]
    apply listSumInt_congr
    intro p hp
    have hvp := List.all_eq_true.mp (allWords_valid 4 5) p hp
    simp [hvp, α, basisMor]
  have hβ : IsCocycle univDGCat 0 (X := (3 : Fin 6)) (Y := (4 : Fin 6)) β := by
    refine ⟨basisMor_isDeg .bet, ?_⟩
    funext q
    have hq := isValidWord_mem_allWords 3 4 q.val q.property
    have hcheck : (allWords 3 4).all (fun q =>
        listSumInt ((allWords 3 4).map fun p =>
          (if p == [.bet] then 1 else 0) * dCoeff p q) == 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD β q = 0
    unfold uD
    rw [← h1]
    apply listSumInt_congr
    intro p hp
    have hvp := List.all_eq_true.mp (allWords_valid 3 4) p hp
    simp [hvp, β, basisMor]
  have hγ : IsCocycle univDGCat 0 (X := (2 : Fin 6)) (Y := (3 : Fin 6)) γ := by
    refine ⟨basisMor_isDeg .gam, ?_⟩
    funext q
    have hq := isValidWord_mem_allWords 2 3 q.val q.property
    have hcheck : (allWords 2 3).all (fun q =>
        listSumInt ((allWords 2 3).map fun p =>
          (if p == [.gam] then 1 else 0) * dCoeff p q) == 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD γ q = 0
    unfold uD
    rw [← h1]
    apply listSumInt_congr
    intro p hp
    have hvp := List.all_eq_true.mp (allWords_valid 2 3) p hp
    simp [hvp, γ, basisMor]
  have hδ : IsCocycle univDGCat 0 (X := (1 : Fin 6)) (Y := (2 : Fin 6)) δ := by
    refine ⟨basisMor_isDeg .del, ?_⟩
    funext q
    have hq := isValidWord_mem_allWords 1 2 q.val q.property
    have hcheck : (allWords 1 2).all (fun q =>
        listSumInt ((allWords 1 2).map fun p =>
          (if p == [.del] then 1 else 0) * dCoeff p q) == 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD δ q = 0
    unfold uD
    rw [← h1]
    apply listSumInt_congr
    intro p hp
    have hvp := List.all_eq_true.mp (allWords_valid 1 2) p hp
    simp [hvp, δ, basisMor]
  have hε : IsCocycle univDGCat 0 (X := (0 : Fin 6)) (Y := (1 : Fin 6)) ε := by
    refine ⟨basisMor_isDeg .eps, ?_⟩
    funext q
    have hq := isValidWord_mem_allWords 0 1 q.val q.property
    have hcheck : (allWords 0 1).all (fun q =>
        listSumInt ((allWords 0 1).map fun p =>
          (if p == [.eps] then 1 else 0) * dCoeff p q) == 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD ε q = 0
    unfold uD
    rw [← h1]
    apply listSumInt_congr
    intro p hp
    have hvp := List.all_eq_true.mp (allWords_valid 0 1) p hp
    simp [hvp, ε, basisMor]
  have hab_d : univDGCat.d (X := (3 : Fin 6)) (Y := (5 : Fin 6)) h_ab =
      univDGCat.comp (X := (3 : Fin 6)) (Y := (4 : Fin 6)) (Z := (5 : Fin 6)) α β := by
    funext q
    have hq := isValidWord_mem_allWords 3 5 q.val q.property
    have hcheck : (allWords 3 5).all (fun q =>
        listSumInt ((allWords 3 5).map fun p =>
          (if p == [.h35] then 1 else 0) * dCoeff p q) ==
        match exactSplit 3 4 5 q with
        | some (p1, p2) => (if p1 == [.alp] then 1 else 0) * (if p2 == [.bet] then 1 else 0)
        | none => 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD h_ab q = uComp α β q
    unfold uD uComp
    have hL : listSumInt ((allWords 3 5).map fun p =>
        if hp : isValidWord 3 5 p = true then h_ab ⟨p, hp⟩ * dCoeff p q.val else 0) =
        listSumInt ((allWords 3 5).map fun p =>
          (if p == [.h35] then 1 else 0) * dCoeff p q.val) := by
      apply listSumInt_congr; intro p hp
      have hvp := List.all_eq_true.mp (allWords_valid 3 5) p hp
      simp [hvp, h_ab, basisMor]
    rw [hL, h1]
    cases hs : exactSplit 3 4 5 q.val with
    | none => rfl
    | some pq =>
      rcases pq with ⟨p1, p2⟩
      rcases exactSplit_sound 3 4 5 q.val p1 p2 q.property hs with ⟨_, hp1, hp2⟩
      simp [hp1, hp2, α, β, basisMor]
  have hbc_d : univDGCat.d (X := (2 : Fin 6)) (Y := (4 : Fin 6)) h_bc =
      univDGCat.comp (X := (2 : Fin 6)) (Y := (3 : Fin 6)) (Z := (4 : Fin 6)) β γ := by
    funext q
    have hq := isValidWord_mem_allWords 2 4 q.val q.property
    have hcheck : (allWords 2 4).all (fun q =>
        listSumInt ((allWords 2 4).map fun p =>
          (if p == [.h24] then 1 else 0) * dCoeff p q) ==
        match exactSplit 2 3 4 q with
        | some (p1, p2) => (if p1 == [.bet] then 1 else 0) * (if p2 == [.gam] then 1 else 0)
        | none => 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD h_bc q = uComp β γ q
    unfold uD uComp
    have hL : listSumInt ((allWords 2 4).map fun p =>
        if hp : isValidWord 2 4 p = true then h_bc ⟨p, hp⟩ * dCoeff p q.val else 0) =
        listSumInt ((allWords 2 4).map fun p =>
          (if p == [.h24] then 1 else 0) * dCoeff p q.val) := by
      apply listSumInt_congr; intro p hp
      have hvp := List.all_eq_true.mp (allWords_valid 2 4) p hp
      simp [hvp, h_bc, basisMor]
    rw [hL, h1]
    cases hs : exactSplit 2 3 4 q.val with
    | none => rfl
    | some pq =>
      rcases pq with ⟨p1, p2⟩
      rcases exactSplit_sound 2 3 4 q.val p1 p2 q.property hs with ⟨_, hp1, hp2⟩
      simp [hp1, hp2, β, γ, basisMor]
  have hcd_d : univDGCat.d (X := (1 : Fin 6)) (Y := (3 : Fin 6)) h_cd =
      univDGCat.comp (X := (1 : Fin 6)) (Y := (2 : Fin 6)) (Z := (3 : Fin 6)) γ δ := by
    funext q
    have hq := isValidWord_mem_allWords 1 3 q.val q.property
    have hcheck : (allWords 1 3).all (fun q =>
        listSumInt ((allWords 1 3).map fun p =>
          (if p == [.h13] then 1 else 0) * dCoeff p q) ==
        match exactSplit 1 2 3 q with
        | some (p1, p2) => (if p1 == [.gam] then 1 else 0) * (if p2 == [.del] then 1 else 0)
        | none => 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD h_cd q = uComp γ δ q
    unfold uD uComp
    have hL : listSumInt ((allWords 1 3).map fun p =>
        if hp : isValidWord 1 3 p = true then h_cd ⟨p, hp⟩ * dCoeff p q.val else 0) =
        listSumInt ((allWords 1 3).map fun p =>
          (if p == [.h13] then 1 else 0) * dCoeff p q.val) := by
      apply listSumInt_congr; intro p hp
      have hvp := List.all_eq_true.mp (allWords_valid 1 3) p hp
      simp [hvp, h_cd, basisMor]
    rw [hL, h1]
    cases hs : exactSplit 1 2 3 q.val with
    | none => rfl
    | some pq =>
      rcases pq with ⟨p1, p2⟩
      rcases exactSplit_sound 1 2 3 q.val p1 p2 q.property hs with ⟨_, hp1, hp2⟩
      simp [hp1, hp2, γ, δ, basisMor]
  have hde_d : univDGCat.d (X := (0 : Fin 6)) (Y := (2 : Fin 6)) h_de =
      univDGCat.comp (X := (0 : Fin 6)) (Y := (1 : Fin 6)) (Z := (2 : Fin 6)) δ ε := by
    funext q
    have hq := isValidWord_mem_allWords 0 2 q.val q.property
    have hcheck : (allWords 0 2).all (fun q =>
        listSumInt ((allWords 0 2).map fun p =>
          (if p == [.h02] then 1 else 0) * dCoeff p q) ==
        match exactSplit 0 1 2 q with
        | some (p1, p2) => (if p1 == [.del] then 1 else 0) * (if p2 == [.eps] then 1 else 0)
        | none => 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD h_de q = uComp δ ε q
    unfold uD uComp
    have hL : listSumInt ((allWords 0 2).map fun p =>
        if hp : isValidWord 0 2 p = true then h_de ⟨p, hp⟩ * dCoeff p q.val else 0) =
        listSumInt ((allWords 0 2).map fun p =>
          (if p == [.h02] then 1 else 0) * dCoeff p q.val) := by
      apply listSumInt_congr; intro p hp
      have hvp := List.all_eq_true.mp (allWords_valid 0 2) p hp
      simp [hvp, h_de, basisMor]
    rw [hL, h1]
    cases hs : exactSplit 0 1 2 q.val with
    | none => rfl
    | some pq =>
      rcases pq with ⟨p1, p2⟩
      rcases exactSplit_sound 0 1 2 q.val p1 p2 q.property hs with ⟨_, hp1, hp2⟩
      simp [hp1, hp2, δ, ε, basisMor]
  let m1 : UHom (2 : Fin 6) (5 : Fin 6) := todaRep univDGCat 0 (W := (2 : Fin 6)) (X := (3 : Fin 6)) (Y := (4 : Fin 6)) (Z := (5 : Fin 6)) α h_ab h_bc γ
  let m2 : UHom (1 : Fin 6) (4 : Fin 6) := todaRep univDGCat 0 (W := (1 : Fin 6)) (X := (2 : Fin 6)) (Y := (3 : Fin 6)) (Z := (4 : Fin 6)) β h_bc h_cd δ
  let m3 : UHom (0 : Fin 6) (3 : Fin 6) := todaRep univDGCat 0 (W := (0 : Fin 6)) (X := (1 : Fin 6)) (Y := (2 : Fin 6)) (Z := (3 : Fin 6)) γ h_cd h_de ε
  have hk1_d : univDGCat.d (X := (1 : Fin 6)) (Y := (5 : Fin 6)) k1 =
      univDGCat.comp (X := (1 : Fin 6)) (Y := (2 : Fin 6)) (Z := (5 : Fin 6)) m1 δ := by
    funext q
    have hq := isValidWord_mem_allWords 1 5 q.val q.property
    have hcheck : (allWords 1 5).all (fun q =>
        listSumInt ((allWords 1 5).map fun p =>
          (if p == [.k1] then 1 else 0) * dCoeff p q) ==
        match exactSplit 1 2 5 q with
        | some (p1, p2) =>
          ((match exactSplit 2 4 5 p1 with
            | some (a1, a2) => (if a1 == [.alp] then 1 else 0) * (if a2 == [.h24] then 1 else 0)
            | none => 0) +
           -(match exactSplit 2 3 5 p1 with
            | some (b1, b2) => (if b1 == [.h35] then 1 else 0) * (if b2 == [.gam] then 1 else 0)
            | none => 0)) * (if p2 == [.del] then 1 else 0)
        | none => 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD k1 q = uComp m1 δ q
    unfold uD uComp
    have hL : listSumInt ((allWords 1 5).map fun p =>
        if hp : isValidWord 1 5 p = true then k1 ⟨p, hp⟩ * dCoeff p q.val else 0) =
        listSumInt ((allWords 1 5).map fun p =>
          (if p == [.k1] then 1 else 0) * dCoeff p q.val) := by
      apply listSumInt_congr; intro p hp
      have hvp := List.all_eq_true.mp (allWords_valid 1 5) p hp
      simp [hvp, k1, basisMor]
    rw [hL, h1]
    cases hs : exactSplit 1 2 5 q.val with
    | none => rfl
    | some pq =>
      rcases pq with ⟨p1, p2⟩
      rcases exactSplit_sound 1 2 5 q.val p1 p2 q.property hs with ⟨_, hp1, hp2⟩
      simp only [hp1, hp2, ↓reduceDIte]
      change _ = ((uComp (basisMor .alp) (basisMor .h24) ⟨p1, hp1⟩ +
        -(uComp (basisMor .h35) (basisMor .gam) ⟨p1, hp1⟩)) * basisMor .del ⟨p2, hp2⟩)
      unfold uComp basisMor
      dsimp only [genSrc, genTgt]
      cases hs1 : exactSplit 2 4 5 p1 with
      | none =>
        cases hs2 : exactSplit 2 3 5 p1 with
        | none => rfl
        | some bb =>
          rcases bb with ⟨b1, b2⟩
          rcases exactSplit_sound 2 3 5 p1 b1 b2 hp1 hs2 with ⟨_, hb1, hb2⟩
          simp [hb1, hb2]
      | some aa =>
        rcases aa with ⟨a1, a2⟩
        rcases exactSplit_sound 2 4 5 p1 a1 a2 hp1 hs1 with ⟨_, ha1, ha2⟩
        cases hs2 : exactSplit 2 3 5 p1 with
        | none => simp [ha1, ha2]
        | some bb =>
          rcases bb with ⟨b1, b2⟩
          rcases exactSplit_sound 2 3 5 p1 b1 b2 hp1 hs2 with ⟨_, hb1, hb2⟩
          simp [ha1, ha2, hb1, hb2]
  have hk4_d : univDGCat.d (X := (0 : Fin 6)) (Y := (4 : Fin 6)) k4 =
      univDGCat.comp (X := (0 : Fin 6)) (Y := (3 : Fin 6)) (Z := (4 : Fin 6)) β m3 := by
    funext q
    have hq := isValidWord_mem_allWords 0 4 q.val q.property
    have hcheck : (allWords 0 4).all (fun q =>
        listSumInt ((allWords 0 4).map fun p =>
          (if p == [.k4] then 1 else 0) * dCoeff p q) ==
        match exactSplit 0 3 4 q with
        | some (p1, p2) =>
          (if p1 == [.bet] then 1 else 0) *
          ((match exactSplit 0 2 3 p2 with
            | some (a1, a2) => (if a1 == [.gam] then 1 else 0) * (if a2 == [.h02] then 1 else 0)
            | none => 0) +
           -(match exactSplit 0 1 3 p2 with
            | some (b1, b2) => (if b1 == [.h13] then 1 else 0) * (if b2 == [.eps] then 1 else 0)
            | none => 0))
        | none => 0) = true := by decide
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hcheck q.val hq)
    change uD k4 q = uComp β m3 q
    unfold uD uComp
    have hL : listSumInt ((allWords 0 4).map fun p =>
        if hp : isValidWord 0 4 p = true then k4 ⟨p, hp⟩ * dCoeff p q.val else 0) =
        listSumInt ((allWords 0 4).map fun p =>
          (if p == [.k4] then 1 else 0) * dCoeff p q.val) := by
      apply listSumInt_congr; intro p hp
      have hvp := List.all_eq_true.mp (allWords_valid 0 4) p hp
      simp [hvp, k4, basisMor]
    rw [hL, h1]
    cases hs : exactSplit 0 3 4 q.val with
    | none => rfl
    | some pq =>
      rcases pq with ⟨p1, p2⟩
      rcases exactSplit_sound 0 3 4 q.val p1 p2 q.property hs with ⟨_, hp1, hp2⟩
      simp only [hp1, hp2, ↓reduceDIte]
      change _ = (basisMor .bet ⟨p1, hp1⟩ * (uComp (basisMor .gam) (basisMor .h02) ⟨p2, hp2⟩ +
        -(uComp (basisMor .h13) (basisMor .eps) ⟨p2, hp2⟩)))
      unfold uComp basisMor
      dsimp only [genSrc, genTgt]
      cases hs1 : exactSplit 0 2 3 p2 with
      | none =>
        cases hs2 : exactSplit 0 1 3 p2 with
        | none => rfl
        | some bb =>
          rcases bb with ⟨b1, b2⟩
          rcases exactSplit_sound 0 1 3 p2 b1 b2 hp2 hs2 with ⟨_, hb1, hb2⟩
          simp [hb1, hb2]
      | some aa =>
        rcases aa with ⟨a1, a2⟩
        rcases exactSplit_sound 0 2 3 p2 a1 a2 hp2 hs1 with ⟨_, ha1, ha2⟩
        cases hs2 : exactSplit 0 1 3 p2 with
        | none => simp [ha1, ha2]
        | some bb =>
          rcases bb with ⟨b1, b2⟩
          rcases exactSplit_sound 0 1 3 p2 b1 b2 hp2 hs2 with ⟨_, hb1, hb2⟩
          simp [ha1, ha2, hb1, hb2]
  have hgen := prove_toda_jacobi_general univDGCat (0 : Fin 6) (1 : Fin 6) (2 : Fin 6) (3 : Fin 6) (4 : Fin 6) (5 : Fin 6) 0 0 0 0 0
    α β γ δ ε h_ab h_bc h_cd h_de k1 k4
    hα hβ hγ hδ hε
    (basisMor_isDeg .h35) hab_d
    (basisMor_isDeg .h24) hbc_d
    (basisMor_isDeg .h13) hcd_d
    (basisMor_isDeg .h02) hde_d
    (basisMor_isDeg .k1) hk1_d
    (basisMor_isDeg .k4) hk4_d
  rcases hgen.2.2.1 with ⟨k2, k3, hk2_deg, hk2_d, hk3_deg, hk3_d, ht1_br, ht2_br, ht3_br, hsum⟩
  have h01 : (0 : Int) + 0 + 0 - 1 = -1 := rfl
  rw [h01] at ht1_br ht2_br ht3_br hsum
  let t1 : UHom (0 : Fin 6) (5 : Fin 6) := todaRep univDGCat (-1) (W := (0 : Fin 6)) (X := (1 : Fin 6)) (Y := (2 : Fin 6)) (Z := (5 : Fin 6)) m1 k1 h_de ε
  let t2 : UHom (0 : Fin 6) (5 : Fin 6) := todaRep univDGCat 0 (W := (0 : Fin 6)) (X := (1 : Fin 6)) (Y := (4 : Fin 6)) (Z := (5 : Fin 6)) α k2 k3 ε
  let t3 : UHom (0 : Fin 6) (5 : Fin 6) := todaRep univDGCat 0 (W := (0 : Fin 6)) (X := (3 : Fin 6)) (Y := (4 : Fin 6)) (Z := (5 : Fin 6)) α h_ab k4 m3
  have hα_nc : ¬ IsCoboundary univDGCat 0 (X := (4 : Fin 6)) (Y := (5 : Fin 6)) α :=
    not_coboundary_of_no_pred_deg (i := (4 : Fin 6)) (j := (5 : Fin 6)) ⟨[.alp], by decide⟩ (by decide) (by decide)
  have hβ_nc : ¬ IsCoboundary univDGCat 0 (X := (3 : Fin 6)) (Y := (4 : Fin 6)) β :=
    not_coboundary_of_no_pred_deg (i := (3 : Fin 6)) (j := (4 : Fin 6)) ⟨[.bet], by decide⟩ (by decide) (by decide)
  have hγ_nc : ¬ IsCoboundary univDGCat 0 (X := (2 : Fin 6)) (Y := (3 : Fin 6)) γ :=
    not_coboundary_of_no_pred_deg (i := (2 : Fin 6)) (j := (3 : Fin 6)) ⟨[.gam], by decide⟩ (by decide) (by decide)
  have hδ_nc : ¬ IsCoboundary univDGCat 0 (X := (1 : Fin 6)) (Y := (2 : Fin 6)) δ :=
    not_coboundary_of_no_pred_deg (i := (1 : Fin 6)) (j := (2 : Fin 6)) ⟨[.del], by decide⟩ (by decide) (by decide)
  have hε_nc : ¬ IsCoboundary univDGCat 0 (X := (0 : Fin 6)) (Y := (1 : Fin 6)) ε :=
    not_coboundary_of_no_pred_deg (i := (0 : Fin 6)) (j := (1 : Fin 6)) ⟨[.eps], by decide⟩ (by decide) (by decide)
  have hm1_nc : ¬ IsCoboundary univDGCat (-1) (X := (2 : Fin 6)) (Y := (5 : Fin 6)) m1 :=
    not_coboundary_of_no_pred_deg (i := (2 : Fin 6)) (j := (5 : Fin 6)) ⟨[.alp, .h24], by decide⟩ (by decide) (by decide)
  have hm2_nc : ¬ IsCoboundary univDGCat (-1) (X := (1 : Fin 6)) (Y := (4 : Fin 6)) m2 :=
    not_coboundary_of_no_pred_deg (i := (1 : Fin 6)) (j := (4 : Fin 6)) ⟨[.bet, .h13], by decide⟩ (by decide) (by decide)
  have hm3_nc : ¬ IsCoboundary univDGCat (-1) (X := (0 : Fin 6)) (Y := (3 : Fin 6)) m3 :=
    not_coboundary_of_no_pred_deg (i := (0 : Fin 6)) (j := (3 : Fin 6)) ⟨[.gam, .h02], by decide⟩ (by decide) (by decide)
  have ht1_nc : ¬ IsCoboundary univDGCat (-2) (X := (0 : Fin 6)) (Y := (5 : Fin 6)) t1 :=
    not_coboundary_of_no_pred_deg (i := (0 : Fin 6)) (j := (5 : Fin 6)) ⟨[.k1, .eps], by decide⟩ (by decide) (by decide)
  have ht3_nc : ¬ IsCoboundary univDGCat (-2) (X := (0 : Fin 6)) (Y := (5 : Fin 6)) t3 :=
    not_coboundary_of_no_pred_deg (i := (0 : Fin 6)) (j := (5 : Fin 6)) ⟨[.alp, .k4], by decide⟩ (by decide) (by decide)
  have ht2_val : t2 ⟨[.k1, .eps], by decide⟩ ≠ 0 := by
    have h0 := congrFun hsum ⟨[.k1, .eps], by decide⟩
    have ht1_v : t1 ⟨[.k1, .eps], by decide⟩ = -1 := by decide
    have ht3_v : t3 ⟨[.k1, .eps], by decide⟩ = 0 := by decide
    change (t1 ⟨[.k1, .eps], by decide⟩ + t2 ⟨[.k1, .eps], by decide⟩) +
      t3 ⟨[.k1, .eps], by decide⟩ = 0 at h0
    rw [ht1_v, ht3_v] at h0
    omega
  have ht2_nc : ¬ IsCoboundary univDGCat (-2) (X := (0 : Fin 6)) (Y := (5 : Fin 6)) t2 :=
    not_coboundary_of_no_pred_deg (i := (0 : Fin 6)) (j := (5 : Fin 6)) ⟨[.k1, .eps], by decide⟩ ht2_val (by decide)
  exact ⟨univDGCat, (0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6), (4 : Fin 6), (5 : Fin 6), α, β, γ, δ, ε, h_ab, h_bc, h_cd, h_de, k1, k2, k3, k4,
    hα, hα_nc, hβ, hβ_nc, hγ, hγ_nc, hδ, hδ_nc, hε, hε_nc,
    basisMor_isDeg .h35, hab_d,
    basisMor_isDeg .h24, hbc_d,
    basisMor_isDeg .h13, hcd_d,
    basisMor_isDeg .h02, hde_d,
    hm1_nc, hm2_nc, hm3_nc,
    basisMor_isDeg .k1, hk1_d,
    hk2_deg, hk2_d,
    hk3_deg, hk3_d,
    basisMor_isDeg .k4, hk4_d,
    ht1_br, ht1_nc, ht2_br, ht2_nc, ht3_br, ht3_nc, hsum⟩

end UniversalWitness

end OMA.P_mo_479362

theorem OMA.solution : type_of% @OMA.S_mo_479362.main :=
  ⟨fun C X M hdeg => OMA.P_mo_479362.prove_bianchi C X M hdeg,
   fun C => OMA.P_mo_479362.prove_toda_jacobi_general C,
   fun C => OMA.P_mo_479362.prove_toda_jacobi_deg0 C,
   OMA.P_mo_479362.prove_non_degenerate_witness⟩
