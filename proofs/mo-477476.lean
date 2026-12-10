import OMAStatements.S_mo_477476

namespace OMA.P_mo_477476

open OMA.S_mo_477476

-- ============================================================================
-- Section 1: Basic Ring & Characteristic-Zero Integral Domain Lemmas
-- ============================================================================

private theorem add_right_neg (R : CharZeroDomain) (x : R.Carrier) :
    R.add x (R.neg x) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem add_left_cancel (R : CharZeroDomain) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem neg_zero (R : CharZeroDomain) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [R.add_zero] at h
  exact h

private theorem neg_eq_of_add_eq_zero (R : CharZeroDomain) {x y : R.Carrier}
    (h : R.add x y = R.zero) : R.neg x = y := by
  apply add_left_cancel R (a := x)
  rw [add_right_neg, h]

private theorem neg_add (R : CharZeroDomain) (x y : R.Carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  apply neg_eq_of_add_eq_zero
  rw [R.add_assoc, ← R.add_assoc y (R.neg x) (R.neg y), R.add_comm y (R.neg x),
    R.add_assoc (R.neg x) y (R.neg y), add_right_neg, R.add_zero, add_right_neg]

private theorem right_distrib (R : CharZeroDomain) (x y z : R.Carrier) :
    R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm z x, R.mul_comm z y]

private theorem mul_zero (R : CharZeroDomain) (x : R.Carrier) :
    R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.add_zero, R.add_zero]
  exact add_left_cancel R h

private theorem zero_mul (R : CharZeroDomain) (x : R.Carrier) :
    R.mul R.zero x = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem mul_neg (R : CharZeroDomain) (x y : R.Carrier) :
    R.mul x (R.neg y) = R.neg (R.mul x y) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← R.left_distrib, add_right_neg, mul_zero]

private theorem neg_mul (R : CharZeroDomain) (x y : R.Carrier) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private theorem neg_one_mul (R : CharZeroDomain) (x : R.Carrier) :
    R.mul (R.neg R.one) x = R.neg x := by
  rw [neg_mul, R.one_mul]

private theorem mul_neg_one (R : CharZeroDomain) (x : R.Carrier) :
    R.mul x (R.neg R.one) = R.neg x := by
  rw [R.mul_comm, neg_one_mul]

private theorem neg_neg (R : CharZeroDomain) (x : R.Carrier) :
    R.neg (R.neg x) = x := by
  apply neg_eq_of_add_eq_zero
  exact R.add_left_neg x

private theorem sub_zero (R : CharZeroDomain) (x : R.Carrier) :
    sub R x R.zero = x := by
  unfold sub
  rw [neg_zero, R.add_zero]

private theorem sub_self (R : CharZeroDomain) (x : R.Carrier) :
    sub R x x = R.zero := by
  unfold sub
  exact add_right_neg R x

private theorem eq_of_sub_eq_zero (R : CharZeroDomain) {x y : R.Carrier}
    (h : sub R x y = R.zero) : x = y := by
  unfold sub at h
  have h1 := congrArg (fun z => R.add z y) h
  rw [R.add_assoc, R.add_left_neg, R.add_zero, R.zero_add] at h1
  exact h1

private theorem natCast_zero (R : CharZeroDomain) : natCast R 0 = R.zero := rfl

private theorem natCast_succ (R : CharZeroDomain) (k : Nat) :
    natCast R (k + 1) = R.add (natCast R k) R.one := rfl

-- ============================================================================
-- Section 2: Finite Sums, allFin, and Quadratic Polynomial Evaluations
-- ============================================================================

private theorem sumFin_congr (R : CharZeroDomain) {n : Nat}
    {f g : Fin n → R.Carrier} (h : ∀ i, f i = g i) :
    sumFin R f = sumFin R g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem sumFin_zero (R : CharZeroDomain) {n : Nat}
    (f : Fin n → R.Carrier) (h : ∀ i, f i = R.zero) :
    sumFin R f = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last n), R.add_zero]

private theorem sumFin_single (R : CharZeroDomain) :
    ∀ {n : Nat} (i₀ : Fin n) (v : R.Carrier),
      sumFin R (fun i => if i = i₀ then v else R.zero) = v
  | 0, i₀, _ => Fin.elim0 i₀
  | n + 1, i₀, v => by
    refine Fin.lastCases ?_ ?_ i₀
    · simp only [sumFin]
      have h0 : sumFin R (fun i : Fin n => if i.castSucc = Fin.last n then v else R.zero) = R.zero := by
        apply sumFin_zero
        intro i
        have hne : i.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        rw [if_neg hne]
      rw [h0, R.zero_add]
      simp only [↓reduceIte]
    · intro j
      simp only [sumFin]
      have hlast : Fin.last n ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h.symm)
      rw [if_neg hlast, R.add_zero]
      have hcongr : sumFin R (fun i : Fin n => if i.castSucc = j.castSucc then v else R.zero) =
          sumFin R (fun i : Fin n => if i = j then v else R.zero) := by
        apply sumFin_congr
        intro i
        cases decEq i j with
        | isTrue hij =>
          subst hij
          rw [if_pos rfl, if_pos rfl]
        | isFalse hij =>
          have hne : i.castSucc ≠ j.castSucc := fun hc => hij (Fin.castSucc_inj.mp hc)
          rw [if_neg hne, if_neg hij]
      rw [hcongr]
      exact sumFin_single R j v

private theorem sumFin_indicator (R : CharZeroDomain) :
    ∀ {n : Nat} (S : Fin n → Bool),
      sumFin R (indicator R S) = natCast R (setSize S)
  | 0, _ => rfl
  | n + 1, S => by
    simp only [sumFin, setSize]
    have ih := sumFin_indicator R (fun i : Fin n => S i.castSucc)
    change R.add (sumFin R (indicator R (fun i : Fin n => S i.castSucc))) (indicator R S (Fin.last n)) =
      natCast R (setSize (fun i : Fin n => S i.castSucc) + if S (Fin.last n) then 1 else 0)
    rw [ih]
    unfold indicator
    cases h : S (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact R.add_zero _
    · simp only [↓reduceIte]
      exact (natCast_succ R _).symm

private theorem mem_allFin : ∀ {n : Nat} (i : Fin n), i ∈ allFin n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.lastCases ?_ ?_ i
    · unfold allFin
      exact List.mem_append_right _ (List.mem_cons_self ..)
    · intro j
      unfold allFin
      exact List.mem_append_left _ (List.mem_map_of_mem (mem_allFin j))

private theorem evalQuad_vertex (R : CharZeroDomain) {n : Nat} (i : Fin n)
    (x : Fin n → R.Carrier) :
    evalQuad (vertexQuadPoly R i) x = R.mul (x i) (sub R (x i) R.one) := by
  unfold evalQuad vertexQuadPoly
  simp only
  have hq : sumFin R (fun a => sumFin R (fun b =>
      R.mul (if a = i ∧ b = i then R.one else R.zero) (R.mul (x a) (x b)))) =
      R.mul (x i) (x i) := by
    have h1 : sumFin R (fun a => sumFin R (fun b =>
        R.mul (if a = i ∧ b = i then R.one else R.zero) (R.mul (x a) (x b)))) =
        sumFin R (fun a => if a = i then R.mul (x i) (x i) else R.zero) := by
      apply sumFin_congr
      intro a
      cases decEq a i with
      | isTrue ha =>
        subst ha
        rw [if_pos rfl]
        have hinner : sumFin R (fun b =>
            R.mul (if a = a ∧ b = a then R.one else R.zero) (R.mul (x a) (x b))) =
            sumFin R (fun b => if b = a then R.mul (x a) (x a) else R.zero) := by
          apply sumFin_congr
          intro b
          cases decEq b a with
          | isTrue hb =>
            subst hb
            rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, R.one_mul]
          | isFalse hb =>
            have hnot : ¬ (a = a ∧ b = a) := fun h => hb h.2
            rw [if_neg hnot, if_neg hb, zero_mul]
        rw [hinner]
        exact sumFin_single R a (R.mul (x a) (x a))
      | isFalse ha =>
        rw [if_neg ha]
        apply sumFin_zero
        intro b
        have hnot : ¬ (a = i ∧ b = i) := fun h => ha h.1
        rw [if_neg hnot, zero_mul]
    rw [h1]
    exact sumFin_single R i (R.mul (x i) (x i))
  have hl : sumFin R (fun j => R.mul (if j = i then R.neg R.one else R.zero) (x j)) =
      R.neg (x i) := by
    have h1 : sumFin R (fun j => R.mul (if j = i then R.neg R.one else R.zero) (x j)) =
        sumFin R (fun j => if j = i then R.neg (x i) else R.zero) := by
      apply sumFin_congr
      intro j
      cases decEq j i with
      | isTrue hj =>
        subst hj
        rw [if_pos rfl, if_pos rfl, neg_one_mul]
      | isFalse hj =>
        rw [if_neg hj, if_neg hj, zero_mul]
    rw [h1]
    exact sumFin_single R i (R.neg (x i))
  rw [hq, hl, R.add_zero]
  unfold sub
  rw [R.left_distrib, mul_neg_one]

private theorem evalQuad_edge (R : CharZeroDomain) {n : Nat} (u v : Fin n)
    (x : Fin n → R.Carrier) :
    evalQuad (edgeQuadPoly R u v) x = R.mul (x u) (x v) := by
  unfold evalQuad edgeQuadPoly
  simp only
  have hq : sumFin R (fun a => sumFin R (fun b =>
      R.mul (if a = u ∧ b = v then R.one else R.zero) (R.mul (x a) (x b)))) =
      R.mul (x u) (x v) := by
    have h1 : sumFin R (fun a => sumFin R (fun b =>
        R.mul (if a = u ∧ b = v then R.one else R.zero) (R.mul (x a) (x b)))) =
        sumFin R (fun a => if a = u then R.mul (x u) (x v) else R.zero) := by
      apply sumFin_congr
      intro a
      cases decEq a u with
      | isTrue ha =>
        subst ha
        rw [if_pos rfl]
        have hinner : sumFin R (fun b =>
            R.mul (if a = a ∧ b = v then R.one else R.zero) (R.mul (x a) (x b))) =
            sumFin R (fun b => if b = v then R.mul (x a) (x v) else R.zero) := by
          apply sumFin_congr
          intro b
          cases decEq b v with
          | isTrue hb =>
            subst hb
            rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, R.one_mul]
          | isFalse hb =>
            have hnot : ¬ (a = a ∧ b = v) := fun h => hb h.2
            rw [if_neg hnot, if_neg hb, zero_mul]
        rw [hinner]
        exact sumFin_single R v (R.mul (x a) (x v))
      | isFalse ha =>
        rw [if_neg ha]
        apply sumFin_zero
        intro b
        have hnot : ¬ (a = u ∧ b = v) := fun h => ha h.1
        rw [if_neg hnot, zero_mul]
    rw [h1]
    exact sumFin_single R u (R.mul (x u) (x v))
  have hl : sumFin R (fun j => R.mul R.zero (x j)) = R.zero := by
    apply sumFin_zero
    intro j
    exact zero_mul R (x j)
  rw [hq, hl, R.add_zero, R.add_zero]

private theorem evalQuad_size (R : CharZeroDomain) {n : Nat} (k : Nat)
    (x : Fin n → R.Carrier) :
    evalQuad (sizeQuadPoly R k) x = sub R (sumFin R x) (natCast R k) := by
  unfold evalQuad sizeQuadPoly sub
  simp only
  have hq : sumFin R (fun i => sumFin R (fun j => R.mul R.zero (R.mul (x i) (x j)))) = R.zero := by
    apply sumFin_zero
    intro i
    apply sumFin_zero
    intro j
    exact zero_mul R _
  have hl : sumFin R (fun j => R.mul R.one (x j)) = sumFin R x := by
    apply sumFin_congr
    intro j
    exact R.one_mul (x j)
  rw [hq, hl, R.zero_add]

-- ============================================================================
-- Section 3: Part 1 — Exact MIS-to-Quadratic-System Correspondence
-- ============================================================================

private theorem exists_indicator_of_zero_or_one (R : CharZeroDomain) :
    ∀ {n : Nat} (x : Fin n → R.Carrier),
      (∀ i : Fin n, x i = R.zero ∨ x i = R.one) →
      ∃ S : Fin n → Bool, x = indicator R S
  | 0, x, _ => by
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    funext i
    exact Fin.elim0 i
  | n + 1, x, hx => by
    obtain ⟨S', hS'⟩ := exists_indicator_of_zero_or_one R (fun i : Fin n => x i.castSucc)
      (fun i => hx i.castSucc)
    cases hlast : hx (Fin.last n) with
    | inl h0 =>
      refine ⟨Fin.lastCases false S', ?_⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      · unfold indicator
        simp only [Fin.lastCases_last, Bool.false_eq_true, ↓reduceIte]
        exact h0
      · intro j
        unfold indicator
        simp only [Fin.lastCases_castSucc]
        exact congrFun hS' j
    | inr h1 =>
      refine ⟨Fin.lastCases true S', ?_⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      · unfold indicator
        simp only [Fin.lastCases_last, ↓reduceIte]
        exact h1
      · intro j
        unfold indicator
        simp only [Fin.lastCases_castSucc]
        exact congrFun hS' j

private theorem mis_forward (R : CharZeroDomain) (n : Nat) (G : SimpleGraph n) (k : Nat)
    (x : Fin n → R.Carrier) (hsol : IsSolution (misQuadSystem R G k) x) :
    ∃ S : Fin n → Bool, IsIndependentSet G S ∧ setSize S = k ∧ x = indicator R S := by
  have h01 : ∀ i : Fin n, x i = R.zero ∨ x i = R.one := by
    intro i
    have hmem : vertexQuadPoly R i ∈ misQuadSystem R G k := by
      unfold misQuadSystem
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_allFin i)))
    have hev := hsol _ hmem
    rw [evalQuad_vertex] at hev
    cases R.mul_eq_zero _ _ hev with
    | inl h0 => exact Or.inl h0
    | inr h1 => exact Or.inr (eq_of_sub_eq_zero R h1)
  obtain ⟨S, hS⟩ := exists_indicator_of_zero_or_one R x h01
  refine ⟨S, ?_, ?_, hS⟩
  · intro u v hadj
    have hmem : edgeQuadPoly R u v ∈ misQuadSystem R G k := by
      unfold misQuadSystem
      apply List.mem_append_left
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨u, mem_allFin u, ?_⟩
      apply List.mem_map_of_mem
      rw [List.mem_filter]
      exact ⟨mem_allFin v, hadj⟩
    have hev := hsol _ hmem
    rw [evalQuad_edge, hS] at hev
    unfold indicator at hev
    cases hSu : S u
    · exact Or.inl rfl
    · cases hSv : S v
      · exact Or.inr rfl
      · simp only [hSu, hSv, ↓reduceIte] at hev
        rw [R.one_mul] at hev
        exact absurd hev R.one_ne_zero
  · have hmem : sizeQuadPoly R k ∈ misQuadSystem R G k := by
      unfold misQuadSystem
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hev := hsol _ hmem
    rw [evalQuad_size, hS, sumFin_indicator] at hev
    exact R.natCast_injective (setSize S) k (eq_of_sub_eq_zero R hev)

private theorem mis_backward (R : CharZeroDomain) (n : Nat) (G : SimpleGraph n) (k : Nat)
    (S : Fin n → Bool) (hind : IsIndependentSet G S) (hsize : setSize S = k) :
    IsSolution (misQuadSystem R G k) (indicator R S) := by
  intro p hp
  unfold misQuadSystem at hp
  rw [List.mem_append] at hp
  cases hp with
  | inl hp12 =>
    rw [List.mem_append] at hp12
    cases hp12 with
    | inl hp1 =>
      rw [List.mem_map] at hp1
      obtain ⟨i, _, rfl⟩ := hp1
      rw [evalQuad_vertex]
      unfold indicator
      cases S i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact zero_mul R _
      · simp only [↓reduceIte]
        rw [sub_self, mul_zero]
    | inr hp2 =>
      rw [List.mem_flatMap] at hp2
      obtain ⟨u, _, hp2u⟩ := hp2
      rw [List.mem_map] at hp2u
      obtain ⟨v, hv, rfl⟩ := hp2u
      rw [List.mem_filter] at hv
      rw [evalQuad_edge]
      unfold indicator
      cases hind u v hv.2 with
      | inl hSu =>
        rw [hSu]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact zero_mul R _
      | inr hSv =>
        rw [hSv]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_zero R _
  | inr hp3 =>
    rw [List.mem_singleton] at hp3
    subst hp3
    rw [evalQuad_size, sumFin_indicator, hsize, sub_self]

private theorem indicator_injective (R : CharZeroDomain) {n : Nat}
    (S₁ S₂ : Fin n → Bool) (h : indicator R S₁ = indicator R S₂) : S₁ = S₂ := by
  funext i
  have hi := congrFun h i
  unfold indicator at hi
  cases h1 : S₁ i <;> cases h2 : S₂ i
  · rfl
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
    exact absurd hi.symm R.one_ne_zero
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
    exact absurd hi R.one_ne_zero
  · rfl

-- ============================================================================
-- Section 4: Part 2 — Strict Unit Separation (Isolated Points)
-- ============================================================================

private theorem exists_ne_of_fun_ne_bool :
    ∀ {n : Nat} (S₁ S₂ : Fin n → Bool), S₁ ≠ S₂ → ∃ i : Fin n, S₁ i ≠ S₂ i
  | 0, S₁, S₂, hne => by
    exfalso
    apply hne
    funext i
    exact Fin.elim0 i
  | n + 1, S₁, S₂, hne => by
    cases h1 : S₁ (Fin.last n) <;> cases h2 : S₂ (Fin.last n)
    · have hne' : (fun i : Fin n => S₁ i.castSucc) ≠ (fun i : Fin n => S₂ i.castSucc) := by
        intro heq
        apply hne
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [h1, h2]
        · intro j
          exact congrFun heq j
      obtain ⟨j, hj⟩ := exists_ne_of_fun_ne_bool _ _ hne'
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last n, by rw [h1, h2]; decide⟩
    · exact ⟨Fin.last n, by rw [h1, h2]; decide⟩
    · have hne' : (fun i : Fin n => S₁ i.castSucc) ≠ (fun i : Fin n => S₂ i.castSucc) := by
        intro heq
        apply hne
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [h1, h2]
        · intro j
          exact congrFun heq j
      obtain ⟨j, hj⟩ := exists_ne_of_fun_ne_bool _ _ hne'
      exact ⟨j.castSucc, hj⟩

private theorem mis_unit_separated (R : CharZeroDomain) (n : Nat) (G : SimpleGraph n) (k : Nat)
    (x y : Fin n → R.Carrier)
    (hx : IsSolution (misQuadSystem R G k) x)
    (hy : IsSolution (misQuadSystem R G k) y)
    (hne : x ≠ y) :
    ∃ i : Fin n, sub R (x i) (y i) = R.one ∨ sub R (y i) (x i) = R.one := by
  obtain ⟨S₁, _, _, rfl⟩ := mis_forward R n G k x hx
  obtain ⟨S₂, _, _, rfl⟩ := mis_forward R n G k y hy
  have hSne : S₁ ≠ S₂ := fun h => hne (congrArg (indicator R) h)
  obtain ⟨i, hi⟩ := exists_ne_of_fun_ne_bool S₁ S₂ hSne
  refine ⟨i, ?_⟩
  unfold indicator
  cases h1 : S₁ i <;> cases h2 : S₂ i
  · exact absurd (h1.trans h2.symm) hi
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Or.inr (sub_zero R R.one)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Or.inl (sub_zero R R.one)
  · exact absurd (h1.trans h2.symm) hi

-- ============================================================================
-- Section 5: Parts 3 & 4 — Concrete n=2 Question-Family Witnesses
-- ============================================================================

private theorem sumFin_two (R : CharZeroDomain) (f : Fin 2 → R.Carrier) :
    sumFin R f = R.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
  simp only [sumFin, R.zero_add]
  rfl

private theorem sq_sub_one_expand (R : CharZeroDomain) (t : R.Carrier) :
    R.add (R.add (R.mul t t) (R.mul (R.neg (R.add R.one R.one)) t)) R.one =
    R.mul (sub R t R.one) (sub R t R.one) := by
  unfold sub
  rw [R.left_distrib, right_distrib, right_distrib]
  rw [neg_one_mul, mul_neg_one, neg_one_mul, neg_neg]
  rw [neg_mul, right_distrib, R.one_mul, neg_add]
  rw [R.add_assoc (R.mul t t) (R.add (R.neg t) (R.neg t)) R.one]
  rw [R.add_assoc (R.mul t t) (R.neg t) (R.add (R.neg t) R.one)]
  rw [R.add_assoc (R.neg t) (R.neg t) R.one]

private theorem eval_isolated_0 (R : CharZeroDomain) (x : Fin 2 → R.Carrier) :
    evalQuad (diagFamilyEq R (isolatedA R) (isolatedB R) ⟨0, by decide⟩) x =
    R.mul (sub R (x ⟨0, by decide⟩) R.one) (sub R (x ⟨0, by decide⟩) R.one) := by
  unfold evalQuad diagFamilyEq isolatedA isolatedB
  simp only [sumFin_two]
  have h01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
  simp only [↓reduceIte, h01, h10]
  rw [R.one_mul, zero_mul, zero_mul, zero_mul, zero_mul, R.add_zero, R.add_zero, R.add_zero, R.add_zero]
  exact sq_sub_one_expand R (x ⟨0, by decide⟩)

private theorem eval_isolated_1 (R : CharZeroDomain) (x : Fin 2 → R.Carrier) :
    evalQuad (diagFamilyEq R (isolatedA R) (isolatedB R) ⟨1, by decide⟩) x =
    R.mul (sub R (x ⟨1, by decide⟩) R.one) (sub R (x ⟨1, by decide⟩) R.one) := by
  unfold evalQuad diagFamilyEq isolatedA isolatedB
  simp only [sumFin_two]
  have h01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
  simp only [↓reduceIte, h01, h10]
  rw [R.one_mul, zero_mul, zero_mul, zero_mul, zero_mul, R.zero_add, R.zero_add, R.zero_add, R.zero_add]
  exact sq_sub_one_expand R (x ⟨1, by decide⟩)

private theorem isolated_witness_iff (R : CharZeroDomain) (x : Fin 2 → R.Carrier) :
    IsSolution (diagFamilySystem R (isolatedA R) (isolatedB R)) x ↔
    (x ⟨0, by decide⟩ = R.one ∧ x ⟨1, by decide⟩ = R.one) := by
  constructor
  · intro hsol
    have h0 : evalQuad (diagFamilyEq R (isolatedA R) (isolatedB R) ⟨0, by decide⟩) x = R.zero :=
      hsol _ (List.mem_map_of_mem (mem_allFin ⟨0, by decide⟩))
    have h1 : evalQuad (diagFamilyEq R (isolatedA R) (isolatedB R) ⟨1, by decide⟩) x = R.zero :=
      hsol _ (List.mem_map_of_mem (mem_allFin ⟨1, by decide⟩))
    rw [eval_isolated_0] at h0
    rw [eval_isolated_1] at h1
    constructor
    · cases R.mul_eq_zero _ _ h0 with
      | inl h => exact eq_of_sub_eq_zero R h
      | inr h => exact eq_of_sub_eq_zero R h
    · cases R.mul_eq_zero _ _ h1 with
      | inl h => exact eq_of_sub_eq_zero R h
      | inr h => exact eq_of_sub_eq_zero R h
  · intro ⟨hx0, hx1⟩ p hp
    unfold diagFamilySystem at hp
    rw [List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    match i with
    | ⟨0, _⟩ =>
      rw [eval_isolated_0, hx0, sub_self, mul_zero]
    | ⟨1, _⟩ =>
      rw [eval_isolated_1, hx1, sub_self, mul_zero]

private theorem prod_sub_one_expand (R : CharZeroDomain) (a b : R.Carrier) :
    R.add (R.add (R.mul a b) (R.add (R.neg a) (R.neg b))) R.one =
    R.mul (sub R a R.one) (sub R b R.one) := by
  unfold sub
  rw [R.left_distrib, right_distrib, right_distrib]
  rw [mul_neg, R.mul_one, neg_mul, R.one_mul, neg_mul, mul_neg, R.one_mul, neg_neg]
  rw [R.add_assoc (R.mul a b) (R.neg b) (R.add (R.neg a) R.one)]
  rw [R.add_assoc (R.mul a b) (R.add (R.neg a) (R.neg b)) R.one]
  rw [R.add_assoc (R.neg a) (R.neg b) R.one]
  rw [← R.add_assoc (R.neg b) (R.neg a) R.one, R.add_comm (R.neg b) (R.neg a),
    R.add_assoc (R.neg a) (R.neg b) R.one]

private theorem eval_shared_0 (R : CharZeroDomain) (x : Fin 2 → R.Carrier) :
    evalQuad (diagFamilyEq R (sharedCompA R) (sharedCompB R) ⟨0, by decide⟩) x =
    R.mul (sub R (x ⟨0, by decide⟩) R.one) (sub R (x ⟨1, by decide⟩) R.one) := by
  unfold evalQuad diagFamilyEq sharedCompA sharedCompB
  simp only [sumFin_two]
  have h01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
  simp only [↓reduceIte, h01, h10]
  rw [zero_mul, R.one_mul, zero_mul, zero_mul, neg_one_mul, neg_one_mul,
    R.zero_add, R.add_zero, R.add_zero]
  exact prod_sub_one_expand R (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)

private theorem eval_shared_1 (R : CharZeroDomain) (x : Fin 2 → R.Carrier) :
    evalQuad (diagFamilyEq R (sharedCompA R) (sharedCompB R) ⟨1, by decide⟩) x =
    R.mul (sub R (x ⟨1, by decide⟩) R.one) (sub R (x ⟨0, by decide⟩) R.one) := by
  unfold evalQuad diagFamilyEq sharedCompA sharedCompB
  simp only [sumFin_two]
  have h01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
  simp only [↓reduceIte, h01, h10]
  rw [zero_mul, R.one_mul, zero_mul, zero_mul, neg_one_mul, neg_one_mul,
    R.add_zero, R.add_zero, R.zero_add]
  rw [R.add_comm (R.neg (x ⟨0, by decide⟩)) (R.neg (x ⟨1, by decide⟩))]
  exact prod_sub_one_expand R (x ⟨1, by decide⟩) (x ⟨0, by decide⟩)

private theorem shared_component_witness (R : CharZeroDomain) :
    let line : Nat → Fin 2 → R.Carrier :=
      fun t i => if i = ⟨0, by decide⟩ then R.one else natCast R t
    (∀ t : Nat,
      IsSolution (diagFamilySystem R (sharedCompA R) (sharedCompB R)) (line t)) ∧
    (∀ t₁ t₂ : Nat, line t₁ = line t₂ → t₁ = t₂) := by
  constructor
  · intro t p hp
    unfold diagFamilySystem at hp
    rw [List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    match i with
    | ⟨0, _⟩ =>
      rw [eval_shared_0]
      simp only [↓reduceIte, sub_self, zero_mul]
    | ⟨1, _⟩ =>
      rw [eval_shared_1]
      simp only [↓reduceIte, sub_self, mul_zero]
  · intro t₁ t₂ h
    have h1 := congrFun h ⟨1, by decide⟩
    have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
    simp only [hne, ↓reduceIte] at h1
    exact R.natCast_injective t₁ t₂ h1

-- ============================================================================
-- Section 6: Part 5 — Concrete intDomain Graph Witness on path3
-- ============================================================================

private theorem path3_size2_solvable :
    ∃ x : Fin 3 → intDomain.Carrier, IsSolution (misQuadSystem intDomain path3 2) x := by
  let S : Fin 3 → Bool := fun i => i.val == 0 || i.val == 2
  refine ⟨indicator intDomain S, mis_backward intDomain 3 path3 2 S ?_ ?_⟩
  · unfold IsIndependentSet
    decide
  · decide

private theorem path3_size3_unsolvable :
    ¬ ∃ x : Fin 3 → intDomain.Carrier, IsSolution (misQuadSystem intDomain path3 3) x := by
  intro ⟨x, hx⟩
  obtain ⟨S, hind, hsize, _⟩ := mis_forward intDomain 3 path3 3 x hx
  have hadj : path3.adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide
  have hor := hind ⟨0, by decide⟩ ⟨1, by decide⟩ hadj
  have hval : setSize S =
      (if S ⟨0, by decide⟩ then 1 else 0) +
      (if S ⟨1, by decide⟩ then 1 else 0) +
      (if S ⟨2, by decide⟩ then 1 else 0) := by
    simp only [setSize, Nat.zero_add]
    rfl
  rw [hval] at hsize
  have h1le : (if S ⟨1, by decide⟩ = true then 1 else 0) ≤ 1 := by
    cases S ⟨1, by decide⟩ <;> decide
  have h2le : (if S ⟨2, by decide⟩ = true then 1 else 0) ≤ 1 := by
    cases S ⟨2, by decide⟩ <;> decide
  have h0le : (if S ⟨0, by decide⟩ = true then 1 else 0) ≤ 1 := by
    cases S ⟨0, by decide⟩ <;> decide
  cases hor with
  | inl h0 =>
    rw [h0] at hsize
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsize
    omega
  | inr h1 =>
    rw [h1] at hsize
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsize
    omega

end OMA.P_mo_477476

-- ============================================================================
-- Official OMA Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_477476.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R n G k
    exact ⟨OMA.P_mo_477476.mis_forward R n G k,
           OMA.P_mo_477476.mis_backward R n G k,
           OMA.P_mo_477476.indicator_injective R⟩
  · exact OMA.P_mo_477476.mis_unit_separated
  · exact OMA.P_mo_477476.isolated_witness_iff
  · exact OMA.P_mo_477476.shared_component_witness
  · exact ⟨OMA.P_mo_477476.path3_size2_solvable,
           OMA.P_mo_477476.path3_size3_unsolvable⟩
