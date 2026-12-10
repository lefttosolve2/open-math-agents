import OMAStatements.S_mo_388968

open OMA.S_mo_388968

/-! ### Part 1: Universal cochain complex law `δ^{p+1} ∘ δ^p = 0` -/

private theorem f2_add_zero (M : C4ModF2) (x : M.ty) : M.add x M.zero = x :=
  (M.add_comm x M.zero).trans (M.zero_add x)

private theorem f2_add_cancel_right (M : C4ModF2) (a b : M.ty) :
    M.add (M.add a b) b = a := by
  rw [M.add_assoc, M.add_self, f2_add_zero]

private theorem f2_add_pair_cancel (M : C4ModF2) (a b c : M.ty) :
    M.add (M.add b a) (M.add c b) = M.add a c := by
  calc
    M.add (M.add b a) (M.add c b)
        = M.add (M.add a b) (M.add b c) := by rw [M.add_comm b a, M.add_comm c b]
    _ = M.add (M.add (M.add a b) b) c := (M.add_assoc (M.add a b) b c).symm
    _ = M.add a c := by rw [f2_add_cancel_right]

private theorem norm_of_sigma_add (M : C4ModF2) (v : M.ty) :
    let w := M.add (M.act v) v
    M.add (M.add w (M.act w)) (M.add (M.act (M.act w)) (M.act (M.act (M.act w)))) = M.zero := by
  intro w
  let v1 := M.act v
  let v2 := M.act v1
  let v3 := M.act v2
  have h4 : M.act v3 = v := M.act_pow4 v
  have hw1 : M.act w = M.add v2 v1 := M.act_add v1 v
  have hw2 : M.act (M.act w) = M.add v3 v2 := by
    rw [hw1, M.act_add]
  have hw3 : M.act (M.act (M.act w)) = M.add v v3 := by
    rw [hw2, M.act_add, h4]
  rw [hw3, hw2, hw1]
  have hL : M.add (M.add v1 v) (M.add v2 v1) = M.add v v2 := f2_add_pair_cancel M v v1 v2
  have hR : M.add (M.add v3 v2) (M.add v v3) = M.add v2 v := f2_add_pair_cancel M v2 v3 v
  change M.add (M.add (M.add v1 v) (M.add v2 v1)) (M.add (M.add v3 v2) (M.add v v3)) = M.zero
  rw [hL, hR, M.add_comm v2 v, M.add_self]

private theorem sigma_add_of_norm (M : C4ModF2) (v : M.ty) :
    let n := M.add (M.add v (M.act v)) (M.add (M.act (M.act v)) (M.act (M.act (M.act v))))
    M.add (M.act n) n = M.zero := by
  intro n
  let v1 := M.act v
  let v2 := M.act v1
  let v3 := M.act v2
  have h4 : M.act v3 = v := M.act_pow4 v
  have hact : M.act n = n := by
    calc
      M.act n = M.add (M.add v1 v2) (M.add v3 v) := by
        dsimp only [n, v1, v2, v3]
        rw [M.act_add, M.act_add, M.act_add, h4]
      _ = M.add (M.add v1 v2) (M.add v v3) := by rw [M.add_comm v3 v]
      _ = M.add (M.add (M.add v1 v2) v) v3 := (M.add_assoc _ v v3).symm
      _ = M.add (M.add v (M.add v1 v2)) v3 := by rw [M.add_comm (M.add v1 v2) v]
      _ = M.add (M.add (M.add v v1) v2) v3 := by rw [M.add_assoc v v1 v2]
      _ = M.add (M.add v v1) (M.add v2 v3) := M.add_assoc _ v2 v3
  rw [hact, M.add_self]

private theorem mod2_succ_of_zero {p : Nat} (hp : p % 2 = 0) : (p + 1) % 2 = 1 := by
  rw [Nat.add_mod, hp]

private theorem mod2_succ_of_one {p : Nat} (hp : p % 2 = 1) : (p + 1) % 2 = 0 := by
  rw [Nat.add_mod, hp]

private theorem c4Diff_comp (M : C4ModF2) (p : Nat) (v : M.ty) :
    c4Diff M (p + 1) (c4Diff M p v) = M.zero := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · have hp1 : (p + 1) % 2 = 1 := mod2_succ_of_zero hp
    dsimp only [c4Diff]
    rw [if_neg (by rw [hp1]; intro h; cases h), if_pos hp]
    exact norm_of_sigma_add M v
  · have hp1 : (p + 1) % 2 = 0 := mod2_succ_of_one hp
    dsimp only [c4Diff]
    rw [if_pos hp1, if_neg (by rw [hp]; intro h; cases h)]
    exact sigma_add_of_norm M v

/-! ### Part 2: Exact `E₂`-page computation for `trivF2` -/

private theorem c4Diff_trivF2 (p : Nat) (b : Bool) : c4Diff trivF2 p b = false := by
  dsimp only [c4Diff, trivF2]
  split <;> cases b <;> rfl

private theorem trivF2_cohom (p : Nat) :
    ∃ rep : Bool → C4Cocycle trivF2 p,
      (∀ x : C4Cocycle trivF2 p, ∃ b : Bool, C4CohEq trivF2 p x (rep b)) ∧
      (∀ a b : Bool, C4CohEq trivF2 p (rep a) (rep b) ↔ a = b) := by
  let rep : Bool → C4Cocycle trivF2 p := fun b => ⟨b, c4Diff_trivF2 p b⟩
  refine ⟨rep, ?_, ?_⟩
  · intro x
    refine ⟨x.val, ?_⟩
    cases p with
    | zero => rfl
    | succ q =>
      refine ⟨false, ?_⟩
      rw [c4Diff_trivF2 q false]
      dsimp only [rep, trivF2]
      cases x.val <;> rfl
  · intro a b
    cases p with
    | zero => exact Iff.rfl
    | succ q =>
      constructor
      · rintro ⟨u, hu⟩
        rw [c4Diff_trivF2 q u] at hu
        dsimp only [rep, trivF2] at hu
        cases a <;> cases b <;> first | rfl | cases hu
      · intro hab
        subst hab
        refine ⟨false, ?_⟩
        rw [c4Diff_trivF2 q false]
        dsimp only [rep, trivF2]
        cases a <;> rfl

/-! ### Part 3: Shapiro's lemma computation for `indM1` -/

private theorem c4Diff_indM1_even {p : Nat} (hp : p % 2 = 0) (v : Bool × Bool) :
    c4Diff indM1 p v = (xor v.2 v.1, xor v.1 v.2) := by
  dsimp only [c4Diff, indM1]
  rw [if_pos hp]

private theorem c4Diff_indM1_odd {p : Nat} (hp : p % 2 = 1) (v : Bool × Bool) :
    c4Diff indM1 p v = (false, false) := by
  dsimp only [c4Diff, indM1]
  rw [if_neg (by rw [hp]; intro h; cases h)]
  rcases v with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem indM1_cocycle_even_eq {p : Nat} (hp : p % 2 = 0) (x : C4Cocycle indM1 p) :
    x.val.1 = x.val.2 := by
  rcases x with ⟨⟨a, b⟩, hx⟩
  rw [c4Diff_indM1_even hp (a, b)] at hx
  dsimp only at hx ⊢
  cases a <;> cases b <;> first | rfl | cases hx

private theorem indM1_shapiro (p : Nat) :
    ∃ (inv : C4Cocycle indM1 p → Bool) (sec : Bool → C4Cocycle indM1 p),
      (∀ b : Bool, inv (sec b) = b) ∧
      (∀ x y : C4Cocycle indM1 p, C4CohEq indM1 p x y ↔ inv x = inv y) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · -- Even degree p
    let inv : C4Cocycle indM1 p → Bool := fun x => x.val.1
    let sec : Bool → C4Cocycle indM1 p := fun b =>
      ⟨(b, b), by rw [c4Diff_indM1_even hp (b, b)]; cases b <;> rfl⟩
    refine ⟨inv, sec, fun _ => rfl, ?_⟩
    intro x y
    have hx := indM1_cocycle_even_eq hp x
    have hy := indM1_cocycle_even_eq hp y
    cases p with
    | zero =>
      constructor
      · intro hxy; exact congrArg Prod.fst hxy
      · intro h1
        exact Prod.ext h1 (hx.symm.trans (h1.trans hy))
    | succ q =>
      have hq : q % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · have h1 := mod2_succ_of_zero hq0
          rw [hp] at h1; cases h1
        · exact hq1
      constructor
      · rintro ⟨⟨u1, u2⟩, hu⟩
        rw [c4Diff_indM1_odd hq (u1, u2)] at hu
        have h1 : xor x.val.1 y.val.1 = false := congrArg Prod.fst hu
        dsimp only [inv]
        cases hxa : x.val.1 <;> cases hya : y.val.1 <;>
          rw [hxa, hya] at h1 <;> first | rfl | cases h1
      · intro h1
        dsimp only [inv] at h1
        have h2 : x.val.2 = y.val.2 := hx.symm.trans (h1.trans hy)
        refine ⟨(false, false), ?_⟩
        rw [c4Diff_indM1_odd hq (false, false)]
        rcases x with ⟨⟨x1, x2⟩, _⟩
        rcases y with ⟨⟨y1, y2⟩, _⟩
        dsimp only at h1 h2 ⊢
        subst h1; subst h2
        cases x1 <;> cases x2 <;> rfl
  · -- Odd degree p = q + 1 with q even
    cases p with
    | zero => cases hp
    | succ q =>
      have hq : q % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · exact hq0
        · have h0 := mod2_succ_of_one hq1
          rw [hp] at h0; cases h0
      let inv : C4Cocycle indM1 (q + 1) → Bool := fun x => xor x.val.1 x.val.2
      let sec : Bool → C4Cocycle indM1 (q + 1) := fun b =>
        ⟨(b, false), c4Diff_indM1_odd hp (b, false)⟩
      refine ⟨inv, sec, fun b => by cases b <;> rfl, ?_⟩
      intro x y
      rcases x with ⟨⟨x1, x2⟩, _⟩
      rcases y with ⟨⟨y1, y2⟩, _⟩
      constructor
      · rintro ⟨⟨u1, u2⟩, hu⟩
        rw [c4Diff_indM1_even hq (u1, u2)] at hu
        dsimp only [indM1, inv] at hu ⊢
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
          cases u1 <;> cases u2 <;> first | rfl | cases hu
      · intro hinv
        dsimp only [inv] at hinv
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
          first
          | (exact absurd hinv (by decide))
          | (refine ⟨(false, false), ?_⟩; rw [c4Diff_indM1_even hq (false, false)]; rfl)
          | (refine ⟨(true, false), ?_⟩; rw [c4Diff_indM1_even hq (true, false)]; rfl)

/-! ### Part 4: Direct-sum splitting (`E₂`-collapse when `d_M = 0`) -/

private theorem c4Diff_sum (M N : C4ModF2) (p : Nat) (v : M.ty × N.ty) :
    c4Diff (c4Sum M N) p v = (c4Diff M p v.1, c4Diff N p v.2) := by
  dsimp only [c4Diff, c4Sum]
  split <;> rfl

private theorem c4Sum_split (M N : C4ModF2) (p : Nat)
    (x y : C4Cocycle (c4Sum M N) p) :
    ∃ (x₁ y₁ : C4Cocycle M p) (x₂ y₂ : C4Cocycle N p),
      x₁.val = x.val.1 ∧ y₁.val = y.val.1 ∧ x₂.val = x.val.2 ∧ y₂.val = y.val.2 ∧
      (C4CohEq (c4Sum M N) p x y ↔ C4CohEq M p x₁ y₁ ∧ C4CohEq N p x₂ y₂) := by
  let x₁ : C4Cocycle M p := ⟨x.val.1, congrArg Prod.fst ((c4Diff_sum M N p x.val).symm.trans x.property)⟩
  let y₁ : C4Cocycle M p := ⟨y.val.1, congrArg Prod.fst ((c4Diff_sum M N p y.val).symm.trans y.property)⟩
  let x₂ : C4Cocycle N p := ⟨x.val.2, congrArg Prod.snd ((c4Diff_sum M N p x.val).symm.trans x.property)⟩
  let y₂ : C4Cocycle N p := ⟨y.val.2, congrArg Prod.snd ((c4Diff_sum M N p y.val).symm.trans y.property)⟩
  refine ⟨x₁, y₁, x₂, y₂, rfl, rfl, rfl, rfl, ?_⟩
  cases p with
  | zero =>
    constructor
    · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  | succ q =>
    constructor
    · rintro ⟨⟨u₁, u₂⟩, hu⟩
      rw [c4Diff_sum] at hu
      exact ⟨⟨u₁, congrArg Prod.fst hu⟩, ⟨u₂, congrArg Prod.snd hu⟩⟩
    · rintro ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩⟩
      refine ⟨(u₁, u₂), ?_⟩
      rw [c4Diff_sum]
      exact Prod.ext h1 h2

/-! ### Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_388968.main := by
  refine ⟨c4Diff_comp, trivF2_cohom, indM1_shapiro, c4Sum_split, ?_⟩
  -- (5) Non-trivial C₄-equivariant short exact sequence 0 → M⁰ → M¹ → M² → 0
  let d0 : trivF2.ty → indM1.ty := fun x => (x, x)
  let d1 : indM1.ty → trivF2.ty := fun y => xor y.1 y.2
  refine ⟨d0, d1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rfl
  · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · intro x y h; exact congrArg Prod.fst h
  · intro x; cases x <;> rfl
  · rintro ⟨a, b⟩ h
    cases a <;> cases b <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩ | cases h
  · intro z; exact ⟨(z, false), by cases z <;> rfl⟩
  · intro k
    have hev : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
    refine ⟨?_, ?_⟩
    · rw [c4Diff_indM1_even hev]; rfl
    · intro h; cases h
  · intro k
    have hodd : (2 * k + 1) % 2 = 1 := mod2_succ_of_zero (Nat.mul_mod_right 2 k)
    exact c4Diff_indM1_odd hodd (true, false)
