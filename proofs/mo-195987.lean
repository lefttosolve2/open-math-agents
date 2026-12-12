import OMAStatements.S_mo_195987

namespace OMA.P_mo_195987

open OMA.S_mo_195987

/-! ### Part 1: Fibrewise infinite symmetric power `SP_Y^∞(X, s)` -/

private lemma fiberSP_base_eq_zero {X Y : Type} (f : X → Y) (s : Y → X)
    (hsec : ∀ y, f (s y) = y) (y : Y) :
    ∀ n : ℕ,
      Quot.mk (FiberSPRel f s hsec) ⟨y, n, fun _ => ⟨s y, hsec y⟩⟩ =
        fiberSPZero f s hsec y
  | 0 => by
      have h0 : (fun _ : Fin 0 => (⟨s y, hsec y⟩ : Fiber f y)) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rw [h0]
      rfl
  | n + 1 => by
      have hsnoc :
          Fin.snoc (α := fun _ => Fiber f y)
            (fun _ : Fin n => ⟨s y, hsec y⟩) ⟨s y, hsec y⟩ =
            fun _ : Fin (n + 1) => ⟨s y, hsec y⟩ := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp
      have hrel :
          Quot.mk (FiberSPRel f s hsec) ⟨y, n, fun _ => ⟨s y, hsec y⟩⟩ =
            Quot.mk (FiberSPRel f s hsec) ⟨y, n + 1, fun _ => ⟨s y, hsec y⟩⟩ := by
        rw [← hsnoc]
        exact Quot.sound (FiberSPRel.snoc_base y n (fun _ => ⟨s y, hsec y⟩))
      exact hrel.symm.trans (fiberSP_base_eq_zero f s hsec y n)

private theorem part1_fiberSP {X Y : Type} (f : X → Y) (s : Y → X)
    (hsec : ∀ y, f (s y) = y) :
    (∀ y : Y, fiberSPProj (fiberSPZero f s hsec y) = y) ∧
    (∀ (y : Y) (n : ℕ),
      Quot.mk (FiberSPRel f s hsec) ⟨y, n, fun _ => ⟨s y, hsec y⟩⟩ =
        fiberSPZero f s hsec y) ∧
    (∀ (M : Y → Type) [∀ y, AddCommMonoid (M y)]
        (φ : ∀ y : Y, Fiber f y → M y),
      (∀ y : Y, φ y ⟨s y, hsec y⟩ = 0) →
      ∃! Φ : FiberSP f s hsec → Σ y : Y, M y,
        (∀ (y : Y) (n : ℕ) (v : Fin n → Fiber f y),
          Φ (Quot.mk _ ⟨y, n, v⟩) = ⟨y, ∑ i : Fin n, φ y (v i)⟩) ∧
        (∀ y : Y, Φ (fiberSPZero f s hsec y) = ⟨y, 0⟩) ∧
        (∀ (y : Y) (x : Fiber f y), Φ (fiberSPSingle f s hsec y x) = ⟨y, φ y x⟩)) := by
  refine ⟨fun _ => rfl, fiberSP_base_eq_zero f s hsec, ?_⟩
  intro M _ φ hφ
  let Φ : FiberSP f s hsec → Σ y : Y, M y :=
    Quot.lift (fun p => ⟨p.1, ∑ i : Fin p.2.1, φ p.1 (p.2.2 i)⟩) (by
      intro a b h
      cases h with
      | perm y n v σ =>
          dsimp only
          congr 1
          exact Equiv.sum_comp σ (fun i => φ y (v i))
      | snoc_base y n v =>
          dsimp only
          congr 1
          rw [Fin.sum_univ_castSucc]
          simp [hφ y])
  refine ⟨Φ, ⟨fun _ _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro y
    change (⟨y, ∑ i : Fin 0, φ y (Fin.elim0 i)⟩ : Σ y : Y, M y) = ⟨y, 0⟩
    simp
  · intro y x
    change (⟨y, ∑ _i : Fin 1, φ y x⟩ : Σ y : Y, M y) = ⟨y, φ y x⟩
    simp [one_nsmul]
  · intro Ψ hΨ
    funext z
    induction z using Quot.ind with
    | _ p =>
        rcases p with ⟨y, n, v⟩
        exact hΨ.1 y n v

/-! ### Part 2: Disjoint basepoint `F_+` breaks connectedness -/

private theorem part2_disjointBase (F : Type) :
    ∃ deg : FiberSP (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl) → ℕ,
      deg (fiberSPZero (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl) ()) = 0 ∧
      (∀ (n : ℕ) (v : Fin n → Fiber (disjointBaseProj F) ()),
        deg (Quot.mk _ ⟨(), n, v⟩) =
          ∑ i : Fin n, match (v i).1 with | none => 0 | some _ => 1) ∧
      (∀ (n : ℕ) (v w : Fin n → Fiber (disjointBaseProj F) ()),
        (∀ i : Fin n, (v i).1 = none ↔ (w i).1 = none) →
        deg (Quot.mk _ ⟨(), n, v⟩) = deg (Quot.mk _ ⟨(), n, w⟩)) ∧
      (Nonempty F → ∀ k : ℕ, ∃ z, deg z = k) := by
  obtain ⟨_, _, hup⟩ := part1_fiberSP (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl)
  let φ : ∀ y : Unit, Fiber (disjointBaseProj F) y → ℕ :=
    fun _ x => match x.1 with | none => 0 | some _ => 1
  obtain ⟨Φ, ⟨hΦ_mk, hΦ_zero, _⟩, _⟩ := hup (fun _ => ℕ) φ (fun _ => rfl)
  refine ⟨fun z => (Φ z).2, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hΦ_zero]
  · intro n v
    dsimp only
    rw [hΦ_mk () n v]
  · intro n v w hvw
    dsimp only
    rw [hΦ_mk () n v, hΦ_mk () n w]
    dsimp only [φ]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi := hvw i
    cases hv : (v i).1 <;> cases hw : (w i).1
    · rfl
    · exfalso
      have hnone : (w i).1 = none := hi.mp hv
      rw [hw] at hnone
      cases hnone
    · exfalso
      have hnone : (v i).1 = none := hi.mpr hw
      rw [hv] at hnone
      cases hnone
    · rfl
  · intro ⟨x₀⟩ k
    refine ⟨Quot.mk (FiberSPRel (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl))
      ⟨(), k, fun _ => ⟨some x₀, rfl⟩⟩, ?_⟩
    dsimp only
    rw [hΦ_mk () k (fun _ => ⟨some x₀, rfl⟩)]
    simp [φ]

/-! ### Part 3a: Zeroless abelian groups ↔ abelian groups -/

private lemma tern_left_id {H : Type} (Z : ZerolessAbGroup H) (x y : H) :
    Z.tern y y x = x := by
  rw [Z.tern_comm, Z.tern_right_id]

private theorem part3a_heap_group (H : Type) (Z : ZerolessAbGroup H) :
    (∀ y : H,
      (∀ a b c : H, Z.tern (Z.tern a y b) y c = Z.tern a y (Z.tern b y c)) ∧
      (∀ a b : H, Z.tern a y b = Z.tern b y a) ∧
      (∀ a : H, Z.tern a y y = a ∧ Z.tern y y a = a) ∧
      (∀ a : H, Z.tern a y (Z.tern y a y) = y ∧ Z.tern (Z.tern y a y) y a = y)) ∧
    (∀ y₁ y₂ : H,
      (∀ x : H, Z.tern (Z.tern x y₁ y₂) y₂ y₁ = x) ∧
      (∀ x : H, Z.tern (Z.tern x y₂ y₁) y₁ y₂ = x) ∧
      Z.tern y₁ y₁ y₂ = y₂ ∧
      (∀ a b : H,
        Z.tern (Z.tern a y₁ b) y₁ y₂ =
          Z.tern (Z.tern a y₁ y₂) y₂ (Z.tern b y₁ y₂))) := by
  refine ⟨?_, ?_⟩
  · intro y
    refine ⟨fun a b c => Z.tern_assoc a y b y c, fun a b => Z.tern_comm a y b,
      fun a => ⟨Z.tern_right_id a y, tern_left_id Z a y⟩, ?_⟩
    intro a
    have hrinv : Z.tern a y (Z.tern y a y) = y := by
      rw [← Z.tern_assoc, Z.tern_right_id, tern_left_id Z]
    exact ⟨hrinv, by rw [Z.tern_comm, hrinv]⟩
  · intro y₁ y₂
    refine ⟨?_, ?_, tern_left_id Z y₂ y₁, ?_⟩
    · intro x
      rw [Z.tern_assoc, tern_left_id Z, Z.tern_right_id]
    · intro x
      rw [Z.tern_assoc, tern_left_id Z, Z.tern_right_id]
    · intro a b
      rw [← Z.tern_assoc, Z.tern_assoc a y₁ y₂ y₂ b, tern_left_id Z]

private theorem part3a_group_heap (A : Type) [AddCommGroup A] :
    (∀ x y : A, x - y + y = x) ∧
    (∀ x y z : A, x - y + z = z - y + x) ∧
    (∀ x y z t u : A, (x - y + z) - t + u = x - y + (z - t + u)) := by
  refine ⟨sub_add_cancel, ?_, ?_⟩
  · intro x y z
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-y) z, ← add_assoc,
      add_comm x z, add_assoc, add_comm x (-y), ← add_assoc]
  · intro x y z t u
    simp [sub_eq_add_neg, add_assoc]

/-! ### Part 3b: Free zeroless abelian group and pointed free abelian group equivalence -/

private lemma sum_comp_cast {G : Type} [AddCommMonoid G] {m n : ℕ} (h : m = n)
    (f : Fin n → G) :
    (∑ i : Fin m, f (Fin.cast h i)) = ∑ i : Fin n, f i := by
  subst h
  rfl

private def appendFin {F : Type} {n : ℕ} (u : Fin n → F) :
    ∀ {m : ℕ}, (Fin m → F) → Fin (n + m) → F
  | 0, _ => u
  | m + 1, v => Fin.snoc (α := fun _ => F) (appendFin u (Fin.init v)) (v (Fin.last m))

private def appendFinPos {F : Type} {n : ℕ} (u : Fin (n + 1) → F) :
    ∀ {m : ℕ}, (Fin m → F) → Fin (n + m + 1) → F
  | 0, _ => u
  | m + 1, v => Fin.snoc (α := fun _ => F) (appendFinPos u (Fin.init v)) (v (Fin.last m))

private lemma sum_appendFin {F G : Type} [AddCommMonoid G] (g : F → G) {n : ℕ}
    (u : Fin n → F) :
    ∀ {m : ℕ} (v : Fin m → F),
      (∑ i : Fin (n + m), g (appendFin u v i)) =
        (∑ i : Fin n, g (u i)) + (∑ j : Fin m, g (v j))
  | 0, _ => by
      simp [appendFin]
  | m + 1, v => by
      have h1 :
          (∑ i : Fin (n + (m + 1)), g (appendFin u v i)) =
            (∑ i : Fin (n + m), g (appendFin u (Fin.init v) i)) + g (v (Fin.last m)) := by
        have hs := Fin.sum_univ_castSucc (n := n + m)
          (fun i => g (Fin.snoc (α := fun _ => F) (appendFin u (Fin.init v)) (v (Fin.last m)) i))
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hs
        exact hs
      have h2 :
          (∑ j : Fin (m + 1), g (v j)) =
            (∑ j : Fin m, g (Fin.init v j)) + g (v (Fin.last m)) :=
        Fin.sum_univ_castSucc (fun j => g (v j))
      rw [h1, h2, sum_appendFin g u (Fin.init v), add_assoc]

private lemma sum_appendFinPos {F G : Type} [AddCommMonoid G] (g : F → G) {n : ℕ}
    (u : Fin (n + 1) → F) :
    ∀ {m : ℕ} (v : Fin m → F),
      (∑ i : Fin (n + m + 1), g (appendFinPos u v i)) =
        (∑ i : Fin (n + 1), g (u i)) + (∑ j : Fin m, g (v j))
  | 0, _ => by
      simp [appendFinPos]
  | m + 1, v => by
      have h1 :
          (∑ i : Fin (n + (m + 1) + 1), g (appendFinPos u v i)) =
            (∑ i : Fin (n + m + 1), g (appendFinPos u (Fin.init v) i)) + g (v (Fin.last m)) := by
        have hs := Fin.sum_univ_castSucc (n := n + m + 1)
          (fun i => g (Fin.snoc (α := fun _ => F) (appendFinPos u (Fin.init v)) (v (Fin.last m)) i))
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hs
        exact hs
      have h2 :
          (∑ j : Fin (m + 1), g (v j)) =
            (∑ j : Fin m, g (Fin.init v j)) + g (v (Fin.last m)) :=
        Fin.sum_univ_castSucc (fun j => g (v j))
      rw [h1, h2, sum_appendFinPos g u (Fin.init v), add_assoc]

private lemma quot_append_pair {F : Type} {n : ℕ} (x : Fin (n + 1) → F) (y : Fin n → F) :
    ∀ {m : ℕ} (w : Fin m → F),
      Quot.mk (FreeHeapRel F) ⟨n, x, y⟩ =
        Quot.mk (FreeHeapRel F) ⟨n + m, appendFinPos x w, appendFin y w⟩
  | 0, _ => rfl
  | m + 1, w => by
      dsimp only [appendFinPos, appendFin]
      exact (quot_append_pair x y (Fin.init w)).trans
        (Quot.sound (FreeHeapRel.snoc_pair (n + m)
          (appendFinPos x (Fin.init w)) (appendFin y (Fin.init w)) (w (Fin.last m))))

private lemma quot_cast_eq {F : Type} {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (x : Fin (k₁ + 1) → F) (y : Fin k₁ → F) :
    Quot.mk (FreeHeapRel F) ⟨k₁, x, y⟩ =
      Quot.mk (FreeHeapRel F)
        ⟨k₂, x ∘ Fin.cast (congrArg (· + 1) h.symm), y ∘ Fin.cast h.symm⟩ := by
  subst h
  rfl

private lemma sum_ite_nonneg {F : Type} [DecidableEq F] (a : F) :
    ∀ {k : ℕ} (u : Fin k → F),
      (0 : ℤ) ≤ ∑ i : Fin k, if u i = a then (1 : ℤ) else 0
  | 0, _ => by simp
  | k + 1, u => by
      rw [Fin.sum_univ_castSucc]
      have ih : (0 : ℤ) ≤ ∑ i : Fin k, if u i.castSucc = a then (1 : ℤ) else 0 :=
        sum_ite_nonneg a (fun i => u i.castSucc)
      by_cases h : u (Fin.last k) = a
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega

private def extendPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases (Fin.last k) (fun j => (σ j).castSucc)
  invFun := Fin.lastCases (Fin.last k) (fun j => (σ.symm j).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp

private lemma exists_perm_of_count_eq {F : Type} [DecidableEq F] :
    ∀ {k : ℕ} (u v : Fin k → F),
      (∀ a : F, (∑ i : Fin k, if u i = a then (1 : ℤ) else 0) =
        ∑ i : Fin k, if v i = a then (1 : ℤ) else 0) →
      ∃ σ : Equiv.Perm (Fin k), u ∘ σ = v
  | 0, _, _, _ => ⟨Equiv.refl _, funext fun i => Fin.elim0 i⟩
  | k + 1, u, v, hcnt => by
      have hex : ∃ i₀ : Fin (k + 1), u i₀ = v (Fin.last k) := by
        by_contra hnone
        have hzero :
            (∑ i : Fin (k + 1), if u i = v (Fin.last k) then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          exact if_neg (fun hi => hnone ⟨i, hi⟩)
        have hpos :
            (0 : ℤ) < ∑ i : Fin (k + 1), if v i = v (Fin.last k) then (1 : ℤ) else 0 := by
          rw [Fin.sum_univ_castSucc, if_pos rfl]
          have hnn :
              (0 : ℤ) ≤ ∑ i : Fin k, if v i.castSucc = v (Fin.last k) then (1 : ℤ) else 0 :=
            sum_ite_nonneg (v (Fin.last k)) (fun i => v i.castSucc)
          omega
        have heq := hcnt (v (Fin.last k))
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap i₀ (Fin.last k)
      let u' : Fin (k + 1) → F := u ∘ τ
      have hu'_last : u' (Fin.last k) = v (Fin.last k) := by
        simp [u', τ, hi₀]
      have hcnt' : ∀ a : F,
          (∑ i : Fin k, if Fin.init u' i = a then (1 : ℤ) else 0) =
            ∑ i : Fin k, if Fin.init v i = a then (1 : ℤ) else 0 := by
        intro a
        have h1 :
            (∑ i : Fin (k + 1), if u' i = a then (1 : ℤ) else 0) =
              ∑ i : Fin (k + 1), if v i = a then (1 : ℤ) else 0 := by
          rw [← hcnt a]
          exact Equiv.sum_comp τ (fun i => if u i = a then (1 : ℤ) else 0)
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hu'_last] at h1
        exact add_right_cancel h1
      obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_count_eq (Fin.init u') (Fin.init v) hcnt'
      refine ⟨(extendPerm σ₀).trans τ, ?_⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      · change u (τ (extendPerm σ₀ (Fin.last k))) = v (Fin.last k)
        simp [extendPerm, τ, hi₀]
      · intro j
        have hj := congrFun hσ₀ j
        simpa [extendPerm, u', Fin.init] using hj

private noncomputable def evalInt {F : Type} (p : RawFreeHeap F) (a : F) : ℤ :=
  letI := Classical.decEq F
  (∑ i : Fin (p.1 + 1), if p.2.1 i = a then (1 : ℤ) else 0) -
    (∑ j : Fin p.1, if p.2.2 j = a then (1 : ℤ) else 0)

private lemma evalInt_respects {F : Type} {p q : RawFreeHeap F}
    (h : FreeHeapRel F p q) : evalInt p = evalInt q := by
  let _ := Classical.decEq F
  funext a
  cases h with
  | perm_pos n x y σ =>
      change (∑ i : Fin (n + 1), if x (σ i) = a then (1 : ℤ) else 0) - _ =
        (∑ i : Fin (n + 1), if x i = a then (1 : ℤ) else 0) - _
      congr 1
      exact Equiv.sum_comp σ (fun i => if x i = a then (1 : ℤ) else 0)
  | perm_neg n x y τ =>
      change _ - (∑ j : Fin n, if y (τ j) = a then (1 : ℤ) else 0) =
        _ - (∑ j : Fin n, if y j = a then (1 : ℤ) else 0)
      congr 1
      exact Equiv.sum_comp τ (fun j => if y j = a then (1 : ℤ) else 0)
  | snoc_pair n x y b =>
      change (∑ i : Fin (n + 1), if x i = a then (1 : ℤ) else 0) -
          (∑ j : Fin n, if y j = a then (1 : ℤ) else 0) =
        (∑ i : Fin (n + 1 + 1),
            if Fin.snoc (α := fun _ => F) x b i = a then (1 : ℤ) else 0) -
          (∑ j : Fin (n + 1),
            if Fin.snoc (α := fun _ => F) y b j = a then (1 : ℤ) else 0)
      have h1 :
          (∑ i : Fin (n + 1 + 1),
              if Fin.snoc (α := fun _ => F) x b i = a then (1 : ℤ) else 0) =
            (∑ i : Fin (n + 1), if x i = a then (1 : ℤ) else 0) +
              (if b = a then (1 : ℤ) else 0) := by
        have hs := Fin.sum_univ_castSucc (n := n + 1)
          (fun i => if Fin.snoc (α := fun _ => F) x b i = a then (1 : ℤ) else 0)
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hs
        exact hs
      have h2 :
          (∑ j : Fin (n + 1),
              if Fin.snoc (α := fun _ => F) y b j = a then (1 : ℤ) else 0) =
            (∑ j : Fin n, if y j = a then (1 : ℤ) else 0) +
              (if b = a then (1 : ℤ) else 0) := by
        have hs := Fin.sum_univ_castSucc (n := n)
          (fun j => if Fin.snoc (α := fun _ => F) y b j = a then (1 : ℤ) else 0)
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hs
        exact hs
      rw [h1, h2]
      omega

private noncomputable def evalIntQ {F : Type} : FreeZerolessAb F → (F → ℤ) :=
  Quot.lift evalInt (fun _ _ h => evalInt_respects h)

private lemma evalIntQ_injective {F : Type} {z₁ z₂ : FreeZerolessAb F}
    (h : evalIntQ z₁ = evalIntQ z₂) : z₁ = z₂ := by
  let _ := Classical.decEq F
  induction z₁ using Quot.ind with
  | _ p =>
    induction z₂ using Quot.ind with
    | _ q =>
      rcases p with ⟨n, x, y⟩
      rcases q with ⟨m, u, v⟩
      have h1 := quot_append_pair x y v
      have h2 := quot_append_pair u v y
      have hcast := quot_cast_eq (Nat.add_comm m n) (appendFinPos u y) (appendFin v y)
      let x' : Fin (n + m + 1) → F := appendFinPos x v
      let y' : Fin (n + m) → F := appendFin y v
      let u' : Fin (n + m + 1) → F :=
        appendFinPos u y ∘ Fin.cast (congrArg (· + 1) (Nat.add_comm m n).symm)
      let v' : Fin (n + m) → F := appendFin v y ∘ Fin.cast (Nat.add_comm m n).symm
      have hneg_cnt : ∀ a : F,
          (∑ j : Fin (n + m), if y' j = a then (1 : ℤ) else 0) =
            ∑ j : Fin (n + m), if v' j = a then (1 : ℤ) else 0 := by
        intro a
        have hy' : (∑ j : Fin (n + m), if y' j = a then (1 : ℤ) else 0) =
            (∑ j : Fin n, if y j = a then (1 : ℤ) else 0) +
              (∑ j : Fin m, if v j = a then (1 : ℤ) else 0) :=
          sum_appendFin (fun b => if b = a then (1 : ℤ) else 0) y v
        have hv' : (∑ j : Fin (n + m), if v' j = a then (1 : ℤ) else 0) =
            (∑ j : Fin m, if v j = a then (1 : ℤ) else 0) +
              (∑ j : Fin n, if y j = a then (1 : ℤ) else 0) := by
          change (∑ j : Fin (n + m),
              if appendFin v y (Fin.cast (Nat.add_comm m n).symm j) = a then (1 : ℤ) else 0) = _
          rw [sum_comp_cast (Nat.add_comm m n).symm
            (fun j => if appendFin v y j = a then (1 : ℤ) else 0)]
          exact sum_appendFin (fun b => if b = a then (1 : ℤ) else 0) v y
        rw [hy', hv', add_comm]
      have hpos_cnt : ∀ a : F,
          (∑ i : Fin (n + m + 1), if x' i = a then (1 : ℤ) else 0) =
            ∑ i : Fin (n + m + 1), if u' i = a then (1 : ℤ) else 0 := by
        intro a
        have ha := congrFun h a
        change (∑ i : Fin (n + 1), if x i = a then (1 : ℤ) else 0) -
            (∑ j : Fin n, if y j = a then (1 : ℤ) else 0) =
          (∑ i : Fin (m + 1), if u i = a then (1 : ℤ) else 0) -
            (∑ j : Fin m, if v j = a then (1 : ℤ) else 0) at ha
        have hx' : (∑ i : Fin (n + m + 1), if x' i = a then (1 : ℤ) else 0) =
            (∑ i : Fin (n + 1), if x i = a then (1 : ℤ) else 0) +
              (∑ j : Fin m, if v j = a then (1 : ℤ) else 0) :=
          sum_appendFinPos (fun b => if b = a then (1 : ℤ) else 0) x v
        have hu' : (∑ i : Fin (n + m + 1), if u' i = a then (1 : ℤ) else 0) =
            (∑ i : Fin (m + 1), if u i = a then (1 : ℤ) else 0) +
              (∑ j : Fin n, if y j = a then (1 : ℤ) else 0) := by
          change (∑ i : Fin (n + m + 1),
              if appendFinPos u y (Fin.cast (congrArg (· + 1) (Nat.add_comm m n).symm) i) = a
                then (1 : ℤ) else 0) = _
          rw [sum_comp_cast (congrArg (· + 1) (Nat.add_comm m n).symm)
            (fun i => if appendFinPos u y i = a then (1 : ℤ) else 0)]
          exact sum_appendFinPos (fun b => if b = a then (1 : ℤ) else 0) u y
        omega
      obtain ⟨σ, hσ⟩ := exists_perm_of_count_eq x' u' hpos_cnt
      obtain ⟨τ, hτ⟩ := exists_perm_of_count_eq y' v' hneg_cnt
      have hmid :
          Quot.mk (FreeHeapRel F) ⟨n + m, x', y'⟩ =
            Quot.mk (FreeHeapRel F) ⟨n + m, u', v'⟩ := by
        have hp : Quot.mk (FreeHeapRel F) ⟨n + m, u', y'⟩ =
            Quot.mk (FreeHeapRel F) ⟨n + m, x', y'⟩ := by
          rw [← hσ]
          exact Quot.sound (FreeHeapRel.perm_pos (n + m) x' y' σ)
        have hn : Quot.mk (FreeHeapRel F) ⟨n + m, u', v'⟩ =
            Quot.mk (FreeHeapRel F) ⟨n + m, u', y'⟩ := by
          rw [← hτ]
          exact Quot.sound (FreeHeapRel.perm_neg (n + m) u' y' τ)
        exact hp.symm.trans hn.symm
      exact h1.trans (hmid.trans (h2.trans hcast).symm)

private def rawTern {F : Type} (p q r : RawFreeHeap F) : RawFreeHeap F :=
  ⟨p.1 + q.1 + r.1 + 1,
    appendFin (appendFin p.2.1 q.2.2) r.2.1 ∘
      Fin.cast (by omega : (p.1 + q.1 + r.1 + 1) + 1 = (p.1 + 1 + q.1) + (r.1 + 1)),
    appendFin (appendFin p.2.2 q.2.1) r.2.2 ∘
      Fin.cast (by omega : p.1 + q.1 + r.1 + 1 = (p.1 + (q.1 + 1)) + r.1)⟩

private lemma evalInt_rawTern {F : Type} (p q r : RawFreeHeap F) (a : F) :
    evalInt (rawTern p q r) a = evalInt p a - evalInt q a + evalInt r a := by
  let _ := Classical.decEq F
  dsimp only [evalInt, rawTern, Function.comp_apply]
  have hpos :
      (∑ i : Fin (p.1 + q.1 + r.1 + 1 + 1),
          if appendFin (appendFin p.2.1 q.2.2) r.2.1
            (Fin.cast (by omega) i) = a then (1 : ℤ) else 0) =
        (∑ i : Fin (p.1 + 1), if p.2.1 i = a then (1 : ℤ) else 0) +
        (∑ j : Fin q.1, if q.2.2 j = a then (1 : ℤ) else 0) +
        (∑ k : Fin (r.1 + 1), if r.2.1 k = a then (1 : ℤ) else 0) := by
    rw [sum_comp_cast (by omega : p.1 + q.1 + r.1 + 1 + 1 = (p.1 + 1 + q.1) + (r.1 + 1))
      (fun i => if appendFin (appendFin p.2.1 q.2.2) r.2.1 i = a then (1 : ℤ) else 0)]
    rw [sum_appendFin (fun b => if b = a then (1 : ℤ) else 0) (appendFin p.2.1 q.2.2) r.2.1,
      sum_appendFin (fun b => if b = a then (1 : ℤ) else 0) p.2.1 q.2.2]
  have hneg :
      (∑ j : Fin (p.1 + q.1 + r.1 + 1),
          if appendFin (appendFin p.2.2 q.2.1) r.2.2
            (Fin.cast (by omega) j) = a then (1 : ℤ) else 0) =
        (∑ j : Fin p.1, if p.2.2 j = a then (1 : ℤ) else 0) +
        (∑ i : Fin (q.1 + 1), if q.2.1 i = a then (1 : ℤ) else 0) +
        (∑ k : Fin r.1, if r.2.2 k = a then (1 : ℤ) else 0) := by
    rw [sum_comp_cast (by omega : p.1 + q.1 + r.1 + 1 = (p.1 + (q.1 + 1)) + r.1)
      (fun j => if appendFin (appendFin p.2.2 q.2.1) r.2.2 j = a then (1 : ℤ) else 0)]
    rw [sum_appendFin (fun b => if b = a then (1 : ℤ) else 0) (appendFin p.2.2 q.2.1) r.2.2,
      sum_appendFin (fun b => if b = a then (1 : ℤ) else 0) p.2.2 q.2.1]
  rw [hpos, hneg]
  omega

private def freeHeapTern {F : Type} :
    FreeZerolessAb F → FreeZerolessAb F → FreeZerolessAb F → FreeZerolessAb F :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => Quot.lift
        (fun r => Quot.mk (FreeHeapRel F) (rawTern p q r))
        (by
          intro r₁ r₂ hr
          apply evalIntQ_injective
          funext a
          change evalInt (rawTern p q r₁) a = evalInt (rawTern p q r₂) a
          rw [evalInt_rawTern, evalInt_rawTern, evalInt_respects hr]))
      (by
        intro q₁ q₂ hq
        funext z
        induction z using Quot.ind with
        | _ r =>
          apply evalIntQ_injective
          funext a
          change evalInt (rawTern p q₁ r) a = evalInt (rawTern p q₂ r) a
          rw [evalInt_rawTern, evalInt_rawTern, evalInt_respects hq]))
    (by
      intro p₁ p₂ hp
      funext y z
      induction y using Quot.ind with
      | _ q =>
        induction z using Quot.ind with
        | _ r =>
          apply evalIntQ_injective
          funext a
          change evalInt (rawTern p₁ q r) a = evalInt (rawTern p₂ q r) a
          rw [evalInt_rawTern, evalInt_rawTern, evalInt_respects hp])

private lemma evalIntQ_freeHeapTern {F : Type} (x y z : FreeZerolessAb F) (a : F) :
    evalIntQ (freeHeapTern x y z) a = evalIntQ x a - evalIntQ y a + evalIntQ z a := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        exact evalInt_rawTern p q r a

private def freeZerolessAbStruct (F : Type) : ZerolessAbGroup (FreeZerolessAb F) where
  tern := freeHeapTern
  tern_right_id x y := by
    apply evalIntQ_injective
    funext a
    rw [evalIntQ_freeHeapTern]
    omega
  tern_comm x y z := by
    apply evalIntQ_injective
    funext a
    rw [evalIntQ_freeHeapTern, evalIntQ_freeHeapTern]
    omega
  tern_assoc x y z t u := by
    apply evalIntQ_injective
    funext a
    simp only [evalIntQ_freeHeapTern]
    omega

private def mkHeap {F : Type} (p : RawFreeHeap F) : FreeZerolessAb F :=
  Quot.mk (FreeHeapRel F) p

private lemma freeHeap_step {F : Type} (n : ℕ) (x : Fin (n + 1 + 1) → F) (y : Fin (n + 1) → F) :
    mkHeap ⟨n + 1, x, y⟩ =
      (freeZerolessAbStruct F).tern
        (mkHeap ⟨n, Fin.init x, Fin.init y⟩)
        (freeHeapPure (y (Fin.last n))) (freeHeapPure (x (Fin.last (n + 1)))) := by
  let _ := Classical.decEq F
  apply evalIntQ_injective
  funext a
  have hr : evalIntQ ((freeZerolessAbStruct F).tern
      (mkHeap ⟨n, Fin.init x, Fin.init y⟩)
      (freeHeapPure (y (Fin.last n))) (freeHeapPure (x (Fin.last (n + 1))))) a =
      evalInt ⟨n, Fin.init x, Fin.init y⟩ a -
        evalInt ⟨0, fun _ => y (Fin.last n), Fin.elim0⟩ a +
        evalInt ⟨0, fun _ => x (Fin.last (n + 1)), Fin.elim0⟩ a :=
    evalIntQ_freeHeapTern (mkHeap ⟨n, Fin.init x, Fin.init y⟩)
      (freeHeapPure (y (Fin.last n))) (freeHeapPure (x (Fin.last (n + 1)))) a
  rw [hr]
  change evalInt ⟨n + 1, x, y⟩ a = _
  dsimp only [evalInt]
  have h1 := Fin.sum_univ_castSucc (n := n + 1)
    (fun i => if x i = a then (1 : ℤ) else 0)
  have h2 := Fin.sum_univ_castSucc (n := n)
    (fun j => if y j = a then (1 : ℤ) else 0)
  have h3 : (∑ _i : Fin (0 + 1), if y (Fin.last n) = a then (1 : ℤ) else 0) =
      if y (Fin.last n) = a then (1 : ℤ) else 0 := by simp
  have h4 : (∑ _i : Fin (0 + 1), if x (Fin.last (n + 1)) = a then (1 : ℤ) else 0) =
      if x (Fin.last (n + 1)) = a then (1 : ℤ) else 0 := by simp
  rw [h1, h2, h3, h4]
  simp only [Fin.init, Fin.sum_univ_zero, sub_zero]
  exact (by omega : ∀ p₁ p₂ q₁ q₂ : ℤ, (p₁ + p₂) - (q₁ + q₂) = p₁ - q₁ - q₂ + p₂) _ _ _ _

private abbrev heapToAddCommGroup {H : Type} (Z : ZerolessAbGroup H) (y₀ : H) : AddCommGroup H :=
  letI : Zero H := ⟨y₀⟩
  letI : Add H := ⟨fun a b => Z.tern a y₀ b⟩
  letI : Neg H := ⟨fun a => Z.tern y₀ a y₀⟩
  { add := (· + ·)
    add_assoc := fun a b c => Z.tern_assoc a y₀ b y₀ c
    zero := 0
    zero_add := fun a => tern_left_id Z a y₀
    add_zero := fun a => Z.tern_right_id a y₀
    add_comm := fun a b => Z.tern_comm a y₀ b
    neg := (- ·)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => by
      change Z.tern (Z.tern y₀ a y₀) y₀ a = y₀
      rw [Z.tern_comm, ← Z.tern_assoc, Z.tern_right_id, tern_left_id Z] }

private lemma heap_tern_eq_sub_add {H : Type} (Z : ZerolessAbGroup H) (y₀ a b c : H) :
    let _ : AddCommGroup H := heapToAddCommGroup Z y₀
    Z.tern a b c = a - b + c := by
  let _ : AddCommGroup H := heapToAddCommGroup Z y₀
  change Z.tern a b c = Z.tern (Z.tern a y₀ (Z.tern y₀ b y₀)) y₀ c
  rw [Z.tern_assoc a y₀ (Z.tern y₀ b y₀) y₀ c,
    Z.tern_assoc y₀ b y₀ y₀ c, tern_left_id Z,
    ← Z.tern_assoc, Z.tern_right_id]

private def evalRawHeap {F H : Type} (Z : ZerolessAbGroup H) (g : F → H) :
    ∀ n : ℕ, (Fin (n + 1) → F) → (Fin n → F) → H
  | 0, x, _ => g (x 0)
  | n + 1, x, y =>
      Z.tern (evalRawHeap Z g n (Fin.init x) (Fin.init y))
        (g (y (Fin.last n))) (g (x (Fin.last (n + 1))))

private lemma evalRawHeap_eq_sum {F H : Type} (Z : ZerolessAbGroup H) (g : F → H) (y₀ : H) :
    ∀ (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F),
      let _ : AddCommGroup H := heapToAddCommGroup Z y₀
      evalRawHeap Z g n x y = (∑ i : Fin (n + 1), g (x i)) - (∑ j : Fin n, g (y j))
  | 0, x, y => by
      let _ : AddCommGroup H := heapToAddCommGroup Z y₀
      dsimp only [evalRawHeap]
      simp
  | n + 1, x, y => by
      let _ : AddCommGroup H := heapToAddCommGroup Z y₀
      dsimp only [evalRawHeap]
      rw [heap_tern_eq_sub_add Z y₀, evalRawHeap_eq_sum Z g y₀ n (Fin.init x) (Fin.init y)]
      have h1 := Fin.sum_univ_castSucc (n := n + 1) (fun i => g (x i))
      have h2 := Fin.sum_univ_castSucc (n := n) (fun j => g (y j))
      rw [h1, h2]
      dsimp only [Fin.init]
      simp only [sub_eq_add_neg, neg_add, add_assoc]
      congr 1
      rw [add_left_comm, add_comm (-g (y (Fin.last n))),
        add_right_comm (-∑ j : Fin n, g (y j.castSucc)) (g (x (Fin.last (n + 1))))
          (-g (y (Fin.last n))),
        add_comm _ (g (x (Fin.last (n + 1))))]

private lemma evalRawHeap_respects {F H : Type} (Z : ZerolessAbGroup H) (g : F → H)
    {p q : RawFreeHeap F} (h : FreeHeapRel F p q) :
    evalRawHeap Z g p.1 p.2.1 p.2.2 = evalRawHeap Z g q.1 q.2.1 q.2.2 := by
  cases h with
  | perm_pos n x y σ =>
      let y₀ : H := g (x 0)
      let _ : AddCommGroup H := heapToAddCommGroup Z y₀
      rw [evalRawHeap_eq_sum Z g y₀ n (x ∘ σ) y, evalRawHeap_eq_sum Z g y₀ n x y]
      congr 1
      exact Equiv.sum_comp σ (fun i => g (x i))
  | perm_neg n x y τ =>
      let y₀ : H := g (x 0)
      let _ : AddCommGroup H := heapToAddCommGroup Z y₀
      rw [evalRawHeap_eq_sum Z g y₀ n x (y ∘ τ), evalRawHeap_eq_sum Z g y₀ n x y]
      congr 1
      exact Equiv.sum_comp τ (fun j => g (y j))
  | snoc_pair n x y a =>
      dsimp only [evalRawHeap]
      have hx : Fin.init (Fin.snoc (α := fun _ => F) x a) = x := by
        funext i; simp [Fin.init]
      have hy : Fin.init (Fin.snoc (α := fun _ => F) y a) = y := by
        funext j; simp [Fin.init]
      rw [hx, hy, Fin.snoc_last, Fin.snoc_last, Z.tern_right_id]

private lemma group_reorder_six {G : Type} [AddCommGroup G] (a₁ a₂ a₃ b₁ b₂ b₃ : G) :
    a₁ + (a₂ + (a₃ + (b₁ + (b₂ + b₃)))) =
      a₁ + (b₁ + (b₂ + (a₂ + (a₃ + b₃)))) := by
  congr 1
  rw [add_left_comm a₃ b₁, add_left_comm a₂ b₁]
  congr 1
  rw [add_left_comm a₃ b₂, add_left_comm a₂ b₂]

private lemma sum_rawTern_eq {F G : Type} [AddCommGroup G] (g : F → G)
    (p q r : RawFreeHeap F) :
    (∑ i : Fin ((rawTern p q r).1 + 1), g ((rawTern p q r).2.1 i)) -
        (∑ j : Fin (rawTern p q r).1, g ((rawTern p q r).2.2 j)) =
      ((∑ i : Fin (p.1 + 1), g (p.2.1 i)) - (∑ j : Fin p.1, g (p.2.2 j))) -
        ((∑ i : Fin (q.1 + 1), g (q.2.1 i)) - (∑ j : Fin q.1, g (q.2.2 j))) +
        ((∑ i : Fin (r.1 + 1), g (r.2.1 i)) - (∑ j : Fin r.1, g (r.2.2 j))) := by
  have hpos :
      (∑ i : Fin ((rawTern p q r).1 + 1), g ((rawTern p q r).2.1 i)) =
        (∑ i : Fin (p.1 + 1), g (p.2.1 i)) +
        (∑ j : Fin q.1, g (q.2.2 j)) +
        (∑ k : Fin (r.1 + 1), g (r.2.1 k)) := by
    change (∑ i : Fin (p.1 + q.1 + r.1 + 1 + 1),
      g (appendFin (appendFin p.2.1 q.2.2) r.2.1 (Fin.cast (by omega) i))) = _
    rw [sum_comp_cast (by omega : p.1 + q.1 + r.1 + 1 + 1 = (p.1 + 1 + q.1) + (r.1 + 1))
      (fun i => g (appendFin (appendFin p.2.1 q.2.2) r.2.1 i))]
    rw [sum_appendFin g (appendFin p.2.1 q.2.2) r.2.1, sum_appendFin g p.2.1 q.2.2]
  have hneg :
      (∑ j : Fin (rawTern p q r).1, g ((rawTern p q r).2.2 j)) =
        (∑ j : Fin p.1, g (p.2.2 j)) +
        (∑ i : Fin (q.1 + 1), g (q.2.1 i)) +
        (∑ k : Fin r.1, g (r.2.2 k)) := by
    change (∑ j : Fin (p.1 + q.1 + r.1 + 1),
      g (appendFin (appendFin p.2.2 q.2.1) r.2.2 (Fin.cast (by omega) j))) = _
    rw [sum_comp_cast (by omega : p.1 + q.1 + r.1 + 1 = (p.1 + (q.1 + 1)) + r.1)
      (fun j => g (appendFin (appendFin p.2.2 q.2.1) r.2.2 j))]
    rw [sum_appendFin g (appendFin p.2.2 q.2.1) r.2.2, sum_appendFin g p.2.2 q.2.1]
  rw [hpos, hneg]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  exact group_reorder_six _ _ _ _ _ _

private lemma rawFreeHeap_zero_eq {F : Type} (x : Fin 1 → F) (y : Fin 0 → F) :
    (⟨0, x, y⟩ : RawFreeHeap F) = ⟨0, fun _ => x 0, Fin.elim0⟩ := by
  have hx : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
  have hy : y = Fin.elim0 := funext fun j => Fin.elim0 j
  exact Sigma.ext rfl (heq_of_eq (Prod.ext hx hy))

private theorem part3b_free_heap (F : Type) :
    ∃ Z : ZerolessAbGroup (FreeZerolessAb F),
      (∀ (H : Type) (ZH : ZerolessAbGroup H) (g : F → H),
        ∃! Φ : FreeZerolessAb F → H,
          (∀ a b c : FreeZerolessAb F,
            Φ (Z.tern a b c) = ZH.tern (Φ a) (Φ b) (Φ c)) ∧
          (∀ x : F, Φ (freeHeapPure x) = g x)) ∧
      (∀ (f₀ : F) (A : Type) [AddCommGroup A] (g : F → A),
        g f₀ = 0 →
        ∃! Ψ : FreeZerolessAb F → A,
          Ψ (freeHeapPure f₀) = 0 ∧
          (∀ a b : FreeZerolessAb F,
            Ψ (Z.tern a (freeHeapPure f₀) b) = Ψ a + Ψ b) ∧
          (∀ x : F, Ψ (freeHeapPure x) = g x) ∧
          (∀ (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F),
            Ψ (Quot.mk _ ⟨n, x, y⟩) =
              (∑ i : Fin (n + 1), g (x i)) - (∑ j : Fin n, g (y j)))) := by
  refine ⟨freeZerolessAbStruct F, ?_, ?_⟩
  · intro H ZH g
    let Φ : FreeZerolessAb F → H :=
      Quot.lift (fun p => evalRawHeap ZH g p.1 p.2.1 p.2.2)
        (fun _ _ h => evalRawHeap_respects ZH g h)
    have hΦ_tern : ∀ a b c : FreeZerolessAb F,
        Φ ((freeZerolessAbStruct F).tern a b c) = ZH.tern (Φ a) (Φ b) (Φ c) := by
      intro a b c
      induction a using Quot.ind with
      | _ p =>
        induction b using Quot.ind with
        | _ q =>
          induction c using Quot.ind with
          | _ r =>
            let y₀ : H := g (p.2.1 0)
            let _ : AddCommGroup H := heapToAddCommGroup ZH y₀
            change evalRawHeap ZH g (rawTern p q r).1 (rawTern p q r).2.1 (rawTern p q r).2.2 =
              ZH.tern (evalRawHeap ZH g p.1 p.2.1 p.2.2)
                (evalRawHeap ZH g q.1 q.2.1 q.2.2)
                (evalRawHeap ZH g r.1 r.2.1 r.2.2)
            rw [evalRawHeap_eq_sum ZH g y₀, heap_tern_eq_sub_add ZH y₀,
              evalRawHeap_eq_sum ZH g y₀, evalRawHeap_eq_sum ZH g y₀, evalRawHeap_eq_sum ZH g y₀]
            exact sum_rawTern_eq g p q r
    refine ⟨Φ, ⟨hΦ_tern, fun _ => rfl⟩, ?_⟩
    intro Φ' ⟨hΦ'_tern, hΦ'_pure⟩
    funext z
    induction z using Quot.ind with
    | _ p =>
      rcases p with ⟨n, x, y⟩
      induction n with
      | zero =>
          rw [rawFreeHeap_zero_eq x y]
          exact hΦ'_pure (x 0)
      | succ n ih =>
          change Φ' (mkHeap ⟨n + 1, x, y⟩) = Φ (mkHeap ⟨n + 1, x, y⟩)
          rw [freeHeap_step n x y, hΦ'_tern, hΦ_tern]
          have hih : Φ' (mkHeap ⟨n, Fin.init x, Fin.init y⟩) =
              Φ (mkHeap ⟨n, Fin.init x, Fin.init y⟩) := ih (Fin.init x) (Fin.init y)
          rw [hih, hΦ'_pure, hΦ'_pure]
          rfl
  · intro f₀ A _ g hgf₀
    let Ψ : FreeZerolessAb F → A :=
      Quot.lift (fun p => (∑ i : Fin (p.1 + 1), g (p.2.1 i)) - (∑ j : Fin p.1, g (p.2.2 j))) (by
        intro p q h
        cases h with
        | perm_pos n x y σ =>
            dsimp only
            congr 1
            exact Equiv.sum_comp σ (fun i => g (x i))
        | perm_neg n x y τ =>
            dsimp only
            congr 1
            exact Equiv.sum_comp τ (fun j => g (y j))
        | snoc_pair n x y a =>
            dsimp only
            have h1 :
                (∑ i : Fin (n + 1 + 1), g (Fin.snoc (α := fun _ => F) x a i)) =
                  (∑ i : Fin (n + 1), g (x i)) + g a := by
              have hs := Fin.sum_univ_castSucc (n := n + 1)
                (fun i => g (Fin.snoc (α := fun _ => F) x a i))
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at hs
              exact hs
            have h2 :
                (∑ j : Fin (n + 1), g (Fin.snoc (α := fun _ => F) y a j)) =
                  (∑ j : Fin n, g (y j)) + g a := by
              have hs := Fin.sum_univ_castSucc (n := n)
                (fun j => g (Fin.snoc (α := fun _ => F) y a j))
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at hs
              exact hs
            rw [h1, h2, add_sub_add_right_eq_sub])
    have hΨ_tern : ∀ a b c : FreeZerolessAb F,
        Ψ ((freeZerolessAbStruct F).tern a b c) = Ψ a - Ψ b + Ψ c := by
      intro a b c
      induction a using Quot.ind with
      | _ p =>
        induction b using Quot.ind with
        | _ q =>
          induction c using Quot.ind with
          | _ r =>
            exact sum_rawTern_eq g p q r
    have hΨ_pure : ∀ x : F, Ψ (freeHeapPure x) = g x := by
      intro x
      change (∑ _i : Fin 1, g x) - (∑ j : Fin 0, g (Fin.elim0 j)) = g x
      simp [one_nsmul]
    have hΨ_zero : Ψ (freeHeapPure f₀) = 0 := by
      rw [hΨ_pure, hgf₀]
    refine ⟨Ψ, ⟨hΨ_zero, ?_, hΨ_pure, fun _ _ _ => rfl⟩, ?_⟩
    · intro a b
      rw [hΨ_tern, hΨ_zero, sub_zero]
    · intro Ψ' ⟨hΨ'_zero, hΨ'_add, hΨ'_pure, _⟩
      have hΨ'_neg : ∀ b : FreeZerolessAb F,
          Ψ' ((freeZerolessAbStruct F).tern (freeHeapPure f₀) b (freeHeapPure f₀)) = -Ψ' b := by
        intro b
        have hsum :
            Ψ' b + Ψ' ((freeZerolessAbStruct F).tern (freeHeapPure f₀) b (freeHeapPure f₀)) = 0 := by
          rw [← hΨ'_add]
          have hinv :
              (freeZerolessAbStruct F).tern b (freeHeapPure f₀)
                  ((freeZerolessAbStruct F).tern (freeHeapPure f₀) b (freeHeapPure f₀)) =
                freeHeapPure f₀ :=
            ((part3a_heap_group (FreeZerolessAb F) (freeZerolessAbStruct F)).1
              (freeHeapPure f₀)).2.2.2 b |>.1
          rw [hinv, hΨ'_zero]
        exact eq_neg_of_add_eq_zero_right hsum
      have hΨ'_tern : ∀ a b c : FreeZerolessAb F,
          Ψ' ((freeZerolessAbStruct F).tern a b c) = Ψ' a - Ψ' b + Ψ' c := by
        intro a b c
        have hdecomp : (freeZerolessAbStruct F).tern a b c =
            (freeZerolessAbStruct F).tern
              ((freeZerolessAbStruct F).tern a (freeHeapPure f₀)
                ((freeZerolessAbStruct F).tern (freeHeapPure f₀) b (freeHeapPure f₀)))
              (freeHeapPure f₀) c :=
          heap_tern_eq_sub_add (freeZerolessAbStruct F) (freeHeapPure f₀) a b c
        rw [hdecomp, hΨ'_add, hΨ'_add, hΨ'_neg, sub_eq_add_neg]
      funext z
      induction z using Quot.ind with
      | _ p =>
        rcases p with ⟨n, x, y⟩
        induction n with
        | zero =>
            rw [rawFreeHeap_zero_eq x y]
            exact (hΨ'_pure (x 0)).trans (hΨ_pure (x 0)).symm
        | succ n ih =>
            change Ψ' (mkHeap ⟨n + 1, x, y⟩) = Ψ (mkHeap ⟨n + 1, x, y⟩)
            rw [freeHeap_step n x y, hΨ'_tern, hΨ_tern]
            have hih : Ψ' (mkHeap ⟨n, Fin.init x, Fin.init y⟩) =
                Ψ (mkHeap ⟨n, Fin.init x, Fin.init y⟩) := ih (Fin.init x) (Fin.init y)
            rw [hih, hΨ'_pure, hΨ'_pure, hΨ_pure, hΨ_pure]

end OMA.P_mo_195987

theorem OMA.solution : type_of% @OMA.S_mo_195987.main := by
  exact ⟨fun f s hsec => OMA.P_mo_195987.part1_fiberSP f s hsec,
    OMA.P_mo_195987.part2_disjointBase,
    OMA.P_mo_195987.part3a_heap_group,
    fun A _ => OMA.P_mo_195987.part3a_group_heap A,
    OMA.P_mo_195987.part3b_free_heap⟩
