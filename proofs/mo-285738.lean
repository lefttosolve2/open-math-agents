import OMAStatements.S_mo_285738

namespace OMA.S_mo_285738.Proof

/-! ## Section 1: General Poset Anti-Automorphism Obstruction (Constructive) -/

private theorem antiAut_top_bot {α : Type} (P : BoundedPoset α) {φ : α → α}
    (hφ : IsAntiAut P.toPosetData φ) : φ P.top = P.bot ∧ φ P.bot = P.top := by
  constructor
  · apply P.le_antisym
    · rcases hφ.bijective.2 P.bot with ⟨y, hy⟩
      rw [← hy]
      exact (hφ.anti y P.top).mp (P.top_isTop y)
    · exact P.bot_isBot (φ P.top)
  · apply P.le_antisym
    · exact P.top_isTop (φ P.bot)
    · rcases hφ.bijective.2 P.top with ⟨y, hy⟩
      rw [← hy]
      exact (hφ.anti P.bot y).mp (P.bot_isBot y)

private theorem antiAut_cover {α : Type} (P : PosetData α) {φ : α → α}
    (hφ : IsAntiAut P φ) {x y : α} (hxy : IsCover P x y) :
    IsCover P (φ y) (φ x) := by
  refine ⟨(hφ.anti x y).mp hxy.1, fun heq => hxy.2.1 (hφ.bijective.1 heq).symm, fun z h1 h2 => ?_⟩
  rcases hφ.bijective.2 z with ⟨w, rfl⟩
  have hwx : P.le x w := (hφ.anti x w).mpr h2
  have hwy : P.le w y := (hφ.anti w y).mpr h1
  rcases hxy.2.2 w hwx hwy with rfl | rfl
  · right; rfl
  · left; rfl

private theorem antiAut_cover_rev {α : Type} (P : PosetData α) {φ : α → α}
    (hφ : IsAntiAut P φ) {x y : α} (hxy : IsCover P (φ y) (φ x)) :
    IsCover P x y := by
  refine ⟨(hφ.anti x y).mpr hxy.1, fun heq => hxy.2.1 (by rw [heq]), fun z h1 h2 => ?_⟩
  have h1' : P.le (φ y) (φ z) := (hφ.anti z y).mp h2
  have h2' : P.le (φ z) (φ x) := (hφ.anti x z).mp h1
  rcases hxy.2.2 (φ z) h1' h2' with hz | hz
  · right; exact hφ.bijective.1 hz
  · left; exact hφ.bijective.1 hz

private theorem list_mem_erase_prop {α : Type} {b : α} {l : List α} (hb : b ∈ l) :
    ∃ l' : List α, l'.length + 1 = l.length ∧ ∀ y : α, y ∈ l → y ≠ b → y ∈ l' := by
  induction hb with
  | head t =>
    refine ⟨t, rfl, fun y hy hne => ?_⟩
    rcases List.mem_cons.mp hy with rfl | ht
    · exact absurd rfl hne
    · exact ht
  | tail c _ ih =>
    rcases ih with ⟨t', hlen, ht'⟩
    refine ⟨c :: t', congrArg Nat.succ hlen, fun y hy hne => ?_⟩
    rcases List.mem_cons.mp hy with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem c (ht' y ht hne)

private theorem list_nodup_rel_length {α : Type} (R : α → α → Prop)
    (huniq : ∀ a1 a2 b, R a1 b → R a2 b → a1 = a2)
    (l1 l2 : List α) (hnd : l1.Nodup)
    (hsub : ∀ a, a ∈ l1 → ∃ b, b ∈ l2 ∧ R a b) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
    rcases hsub a List.mem_cons_self with ⟨ba, hba, hra⟩
    rcases list_mem_erase_prop hba with ⟨l2', hlen, hl2'⟩
    have hsub' : ∀ x, x ∈ t → ∃ b, b ∈ l2' ∧ R x b := by
      intro x hx
      rcases hsub x (List.mem_cons_of_mem a hx) with ⟨bx, hbx, hrx⟩
      refine ⟨bx, hl2' bx hbx (fun heq => ha ?_), hrx⟩
      rw [huniq a x ba hra (heq ▸ hrx)]
      exact hx
    have hle := ih l2' ht hsub'
    change t.length + 1 ≤ l2.length
    omega

private theorem antiAut_cover_obstruction {α : Type} (P : BoundedPoset α)
    (lowerTop upperBot : List α)
    (hnd1 : lowerTop.Nodup) (hnd2 : upperBot.Nodup)
    (h1 : ∀ x, x ∈ lowerTop ↔ IsCover P.toPosetData x P.top)
    (h2 : ∀ y, y ∈ upperBot ↔ IsCover P.toPosetData P.bot y) :
    (∀ φ : α → α, IsAntiAut P.toPosetData φ → φ P.top = P.bot ∧ φ P.bot = P.top) ∧
    (lowerTop.length ≠ upperBot.length → ¬ ∃ φ : α → α, IsAntiAut P.toPosetData φ) := by
  refine ⟨fun φ hφ => antiAut_top_bot P hφ, fun hne ⟨φ, hφ⟩ => hne ?_⟩
  have htb := antiAut_top_bot P hφ
  have hle1 : lowerTop.length ≤ upperBot.length := by
    apply list_nodup_rel_length (fun x y => φ x = y) (fun _ _ _ ha hb => hφ.bijective.1 (ha.trans hb.symm))
      lowerTop upperBot hnd1
    intro x hx
    refine ⟨φ x, (h2 (φ x)).mpr ?_, rfl⟩
    rw [← htb.1]
    exact antiAut_cover P.toPosetData hφ ((h1 x).mp hx)
  have hle2 : upperBot.length ≤ lowerTop.length := by
    apply list_nodup_rel_length (fun y x => φ x = y) (fun _ _ _ ha hb => ha.symm.trans hb)
      upperBot lowerTop hnd2
    intro y hy
    rcases hφ.bijective.2 y with ⟨x, hx⟩
    refine ⟨x, (h1 x).mpr ?_, hx⟩
    apply antiAut_cover_rev P.toPosetData hφ
    rw [htb.1, hx]
    exact (h2 y).mp hy
  omega

/-! ## Section 2: D_4 Quiver Tilting Poset (m = 3) -/

private theorem tilings_ext {m N : Nat} {indecs : Fin N → StarQuiverRep m}
    {T1 T2 : TiltingTuple indecs} (h : T1.summand = T2.summand) : T1 = T2 := by
  cases T1; cases T2; cases h; rfl

private theorem bool_xor_cancel (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_cancel_right (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private theorem fin1_eq (x : Fin 1) : x = ⟨0, by decide⟩ :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt))

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (x : Fin 2) : P x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

private theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (x : Fin 3) : P x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

private theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (x : Fin 4) : P x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

private theorem fin12_cases {P : Fin 12 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩)
    (h8 : P ⟨8, by decide⟩) (h9 : P ⟨9, by decide⟩) (h10 : P ⟨10, by decide⟩) (h11 : P ⟨11, by decide⟩)
    (x : Fin 12) : P x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | _ + 12 => omega

private def d4ExtTable : Fin 12 → Fin 12 → Bool
  | ⟨0, _⟩,  _ => true
  | ⟨1, _⟩,  _ => true
  | ⟨2, _⟩,  _ => true
  | ⟨3, _⟩,  _ => true
  | ⟨4, _⟩,  j => decide (j.val ∈ [1, 4, 5, 6, 7, 8, 10])
  | ⟨5, _⟩,  j => decide (j.val ∈ [2, 4, 5, 6, 7, 9, 10])
  | ⟨6, _⟩,  j => decide (j.val ∈ [3, 4, 5, 6, 8, 9, 10])
  | ⟨7, _⟩,  j => decide (j.val ≠ 0 ∧ j.val ≠ 3)
  | ⟨8, _⟩,  j => decide (j.val ≠ 0 ∧ j.val ≠ 2)
  | ⟨9, _⟩,  j => decide (j.val ≠ 0 ∧ j.val ≠ 1)
  | ⟨10, _⟩, j => decide (j.val ∈ [4, 5, 6, 7, 8, 9, 10])
  | ⟨11, _⟩, j => decide (j.val ≠ 0)

private theorem xor_cancel_3r (a b c d : Bool) :
    xor a (xor b (xor c (xor a (xor b (xor c d))))) = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_cancel_2r (a b c : Bool) :
    xor a (xor b (xor a (xor b c))) = c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_cancel_1r (a b : Bool) :
    xor a (xor b a) = b := by
  cases a <;> cases b <;> rfl

private theorem xor_cancel_mid (a b : Bool) : xor (xor a b) a = b := by
  cases a <;> cases b <;> rfl

private theorem xor_cancel_4 (a b c d : Bool) :
    xor a (xor b (xor c (xor (xor a (xor b c)) d))) = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_cancel_3_1 (a b c : Bool) :
    xor a (xor (xor a (xor b c)) c) = b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem boolSum_false (n : Nat) : boolSum (n := n) (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [boolSum, ih]

private theorem extZero_d4_0 (Y : StarQuiverRep 3) : ExtZero (d4Indecs ⟨0, by decide⟩) Y := by
  intro target
  refine ⟨{ phi0 := fun _ _ => false, phik := fun _ _ _ => false }, fun k => ?_⟩
  revert k; refine fin3_cases (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)

private theorem extZero_d4_1 (Y : StarQuiverRep 3) : ExtZero (d4Indecs ⟨1, by decide⟩) Y := by
  intro target
  refine ⟨{ phi0 := fun _ b => target ⟨0, by decide⟩ ⟨0, by decide⟩ b,
            phik := fun _ _ _ => false }, fun k => ?_⟩
  revert k; refine fin3_cases ?_ (fun a => a.elim0) (fun a => a.elim0)
  intro a b; rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum, boolSum_false]

private theorem extZero_d4_2 (Y : StarQuiverRep 3) : ExtZero (d4Indecs ⟨2, by decide⟩) Y := by
  intro target
  refine ⟨{ phi0 := fun _ b => target ⟨1, by decide⟩ ⟨0, by decide⟩ b,
            phik := fun _ _ _ => false }, fun k => ?_⟩
  revert k; refine fin3_cases (fun a => a.elim0) ?_ (fun a => a.elim0)
  intro a b; rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum, boolSum_false]

private theorem extZero_d4_3 (Y : StarQuiverRep 3) : ExtZero (d4Indecs ⟨3, by decide⟩) Y := by
  intro target
  refine ⟨{ phi0 := fun _ b => target ⟨2, by decide⟩ ⟨0, by decide⟩ b,
            phik := fun _ _ _ => false }, fun k => ?_⟩
  revert k; refine fin3_cases (fun a => a.elim0) (fun a => a.elim0) ?_
  intro a b; rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum, boolSum_false]

private theorem extZero_d4_4 {j : Fin 12} (hj : d4ExtTable ⟨4, by decide⟩ j = true) :
    ExtZero (d4Indecs ⟨4, by decide⟩) (d4Indecs j) := by
  intro target
  have hcase : ∀ (j0 : Fin 12), d4ExtTable ⟨4, by decide⟩ j0 = true →
      ExtZero (d4Indecs ⟨4, by decide⟩) (d4Indecs j0) := by
    refine fin12_cases
      (fun h => absurd h (by decide))
      ?_
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun _ b => b.elim0) (fun a => a.elim0) (fun a => a.elim0)⟩)
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun _ b => b.elim0) (fun a => a.elim0) (fun a => a.elim0)⟩)
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun _ b => b.elim0) (fun a => a.elim0) (fun a => a.elim0)⟩)
      ?_ ?_
      (fun h => absurd h (by decide))
      ?_
      (fun h => absurd h (by decide))
    all_goals
      intro _ target'
      refine ⟨{ phi0 := fun x => x.elim0,
                phik := fun _ _ _ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ }, fun k => ?_⟩
      revert k; refine fin3_cases ?_ (fun a => a.elim0) (fun a => a.elim0)
      intro a b; rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum]
  exact hcase j hj target

private theorem extZero_d4_5 {j : Fin 12} (hj : d4ExtTable ⟨5, by decide⟩ j = true) :
    ExtZero (d4Indecs ⟨5, by decide⟩) (d4Indecs j) := by
  intro target
  have hcase : ∀ (j0 : Fin 12), d4ExtTable ⟨5, by decide⟩ j0 = true →
      ExtZero (d4Indecs ⟨5, by decide⟩) (d4Indecs j0) := by
    refine fin12_cases
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
      ?_
      (fun h => absurd h (by decide))
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun a => a.elim0) (fun _ b => b.elim0) (fun a => a.elim0)⟩)
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun a => a.elim0) (fun _ b => b.elim0) (fun a => a.elim0)⟩)
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun a => a.elim0) (fun _ b => b.elim0) (fun a => a.elim0)⟩)
      ?_
      (fun h => absurd h (by decide))
      ?_ ?_
      (fun h => absurd h (by decide))
    all_goals
      intro _ target'
      refine ⟨{ phi0 := fun x => x.elim0,
                phik := fun _ _ _ => target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ }, fun k => ?_⟩
      revert k; refine fin3_cases (fun a => a.elim0) ?_ (fun a => a.elim0)
      intro a b; rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum]
  exact hcase j hj target

private theorem extZero_d4_6 {j : Fin 12} (hj : d4ExtTable ⟨6, by decide⟩ j = true) :
    ExtZero (d4Indecs ⟨6, by decide⟩) (d4Indecs j) := by
  intro target
  have hcase : ∀ (j0 : Fin 12), d4ExtTable ⟨6, by decide⟩ j0 = true →
      ExtZero (d4Indecs ⟨6, by decide⟩) (d4Indecs j0) := by
    refine fin12_cases
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
      ?_
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun a => a.elim0) (fun a => a.elim0) (fun _ b => b.elim0)⟩)
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun a => a.elim0) (fun a => a.elim0) (fun _ b => b.elim0)⟩)
      (fun _ _ => ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fin3_cases (fun a => a.elim0) (fun a => a.elim0) (fun _ b => b.elim0)⟩)
      (fun h => absurd h (by decide))
      ?_ ?_ ?_
      (fun h => absurd h (by decide))
    all_goals
      intro _ target'
      refine ⟨{ phi0 := fun x => x.elim0,
                phik := fun _ _ _ => target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ }, fun k => ?_⟩
      revert k; refine fin3_cases (fun a => a.elim0) (fun a => a.elim0) ?_
      intro a b; rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum]
  exact hcase j hj target

private theorem extZero_d4_7 {j : Fin 12} (hj : d4ExtTable ⟨7, by decide⟩ j = true) :
    ExtZero (d4Indecs ⟨7, by decide⟩) (d4Indecs j) := by
  intro target
  have hcase : ∀ (j0 : Fin 12), d4ExtTable ⟨7, by decide⟩ j0 = true →
      ExtZero (d4Indecs ⟨7, by decide⟩) (d4Indecs j0) := by
    refine fin12_cases
      (fun h => absurd h (by decide))
      ?_
      (fun _ target' => ⟨{ phi0 := fun _ _ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                            phik := fun _ _ _ => xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                     (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a => a.elim0)⟩)
      (fun h => absurd h (by decide))
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      ?_ ?_
      (fun _ target' => ⟨{ phi0 := fun _ _ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                            phik := fun _ _ _ => xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                     (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a => a.elim0)⟩)
      ?_
      (fun _ target' => ⟨{
        phi0 := fun _ b => if b.val = 0 then target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                            else target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩,
        phik := fun k _ _ =>
          if k.val = 0 then xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
          else xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
                   (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum]))
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum]))
            (fun a => a.elim0)⟩)
    all_goals
      intro _ target'
      refine ⟨{ phi0 := fun _ _ => target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                phik := fun k _ _ => if k.val = 0 then xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                           (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     else false },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a => a.elim0)⟩
  exact hcase j hj target

private theorem extZero_d4_8 {j : Fin 12} (hj : d4ExtTable ⟨8, by decide⟩ j = true) :
    ExtZero (d4Indecs ⟨8, by decide⟩) (d4Indecs j) := by
  intro target
  have hcase : ∀ (j0 : Fin 12), d4ExtTable ⟨8, by decide⟩ j0 = true →
      ExtZero (d4Indecs ⟨8, by decide⟩) (d4Indecs j0) := by
    refine fin12_cases
      (fun h => absurd h (by decide))
      ?_
      (fun h => absurd h (by decide))
      (fun _ target' => ⟨{ phi0 := fun _ _ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                            phik := fun _ _ _ => xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a => a.elim0)
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      ?_ ?_
      (fun _ target' => ⟨{ phi0 := fun _ _ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                            phik := fun _ _ _ => xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a => a.elim0)
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩)
      ?_
      (fun _ target' => ⟨{
        phi0 := fun _ b => if b.val = 0
                            then xor (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
                                          (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
                            else target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩,
        phik := fun k _ _ =>
          if k.val = 0 then xor (xor (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
                                          (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)))
                                (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
          else xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
                   (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_3r])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum]))
            (fun a => a.elim0)
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum]))⟩)
    all_goals
      intro _ target'
      refine ⟨{ phi0 := fun _ _ => target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                phik := fun k _ _ => if k.val = 0 then xor (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                           (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     else false },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a => a.elim0)
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩
  exact hcase j hj target

private theorem extZero_d4_9 {j : Fin 12} (hj : d4ExtTable ⟨9, by decide⟩ j = true) :
    ExtZero (d4Indecs ⟨9, by decide⟩) (d4Indecs j) := by
  intro target
  have hcase : ∀ (j0 : Fin 12), d4ExtTable ⟨9, by decide⟩ j0 = true →
      ExtZero (d4Indecs ⟨9, by decide⟩) (d4Indecs j0) := by
    refine fin12_cases
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
      (fun _ target' => ⟨{ phi0 := fun _ _ => target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                            phik := fun _ _ _ => xor (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                     (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a => a.elim0)
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩)
      ?_
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ target' => ⟨{ phi0 := fun _ _ => target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                            phik := fun _ _ _ => xor (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                     (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a => a.elim0)
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩)
      ?_ ?_ ?_
      (fun _ target' => ⟨{
        phi0 := fun _ b => if b.val = 0 then target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                            else xor (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
                                     (xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                          (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)),
        phik := fun k _ _ =>
          if k.val = 1 then xor (xor (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
                                     (xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                          (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)))
                                (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
          else xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                   (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a => a.elim0)
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_3r]))
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum]))⟩)
    all_goals
      intro _ target'
      refine ⟨{ phi0 := fun _ _ => target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                phik := fun k _ _ => if k.val = 2 then xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                           (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     else false },
        fun k => by
          revert k
          refine fin3_cases
            (fun a => a.elim0)
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩
  exact hcase j hj target

private theorem extZero_d4_10 {j : Fin 12} (hj : d4ExtTable ⟨10, by decide⟩ j = true) :
    ExtZero (d4Indecs ⟨10, by decide⟩) (d4Indecs j) := by
  intro target
  have hcase : ∀ (j0 : Fin 12), d4ExtTable ⟨10, by decide⟩ j0 = true →
      ExtZero (d4Indecs ⟨10, by decide⟩) (d4Indecs j0) := by
    refine fin12_cases
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ target' => ⟨{ phi0 := fun _ _ => target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                            phik := fun k _ _ => xor (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                     (match k with
                                                      | ⟨0, _⟩ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                                                      | ⟨1, _⟩ => target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                                                      | ⟨2, _⟩ => target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩)
      (fun _ target' => ⟨{ phi0 := fun _ _ => target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                            phik := fun k _ _ => xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                                     (match k with
                                                      | ⟨0, _⟩ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                                                      | ⟨1, _⟩ => target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                                                      | ⟨2, _⟩ => target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩)
      ?_ ?_
      (fun h => absurd h (by decide))
    all_goals
      intro _ target'
      refine ⟨{ phi0 := fun _ _ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
                phik := fun k _ _ => xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                         (match k with
                                                      | ⟨0, _⟩ => target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                                                      | ⟨1, _⟩ => target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                                                      | ⟨2, _⟩ => target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩
  exact hcase j hj target

private theorem extZero_d4_11 {j : Fin 12} (hj : d4ExtTable ⟨11, by decide⟩ j = true) :
    ExtZero (d4Indecs ⟨11, by decide⟩) (d4Indecs j) := by
  intro target
  have hcase : ∀ (j0 : Fin 12), d4ExtTable ⟨11, by decide⟩ j0 = true →
      ExtZero (d4Indecs ⟨11, by decide⟩) (d4Indecs j0) := by
    refine fin12_cases
      (fun h => absurd h (by decide))
      (fun _ target' => ⟨{
        phi0 := fun c _ => if c.val = 1 then target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                            else xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩),
        phik := fun _ _ _ => xor (xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                      (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                                 (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_2r])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_1r])⟩)
      ?_ ?_
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      (fun _ _ => ⟨{ phi0 := fun _ b => b.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩)
      ?_ ?_ ?_ ?_
      (fun _ target' => ⟨{
        phi0 := fun c b =>
          if c.val = 0 then
            if b.val = 0 then xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                  (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
            else target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
          else
            if b.val = 0 then target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
            else xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩),
        phik := fun k _ _ =>
          if k.val = 0 then
            xor (xor (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
          else if k.val = 1 then
            xor (xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
                (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
          else false },
        fun k => by
          revert k
          refine fin3_cases
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_2r])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum]))
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_2r]))
            (fun a => fin2_cases
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_1r])
              (by rw [fin1_eq a]; simp [starDiff, d4Indecs, repMk3, boolSum]))⟩)
    ·
      intro _ target'
      refine ⟨{
        phi0 := fun c _ => if c.val = 0 then target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                            else xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩),
        phik := fun k _ _ =>
          if k.val = 1 then xor (xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                                (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
          else false },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_2r])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩
    ·
      intro _ target'
      refine ⟨{
        phi0 := fun c _ => if c.val = 0 then target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                            else target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
        phik := fun k _ _ =>
          if k.val = 2 then xor (xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                                (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
          else false },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_2r])⟩
    ·
      intro _ target'
      refine ⟨{
        phi0 := fun c _ => if c.val = 0 then target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                            else xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩),
        phik := fun k _ _ =>
          if k.val = 1 then xor (xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                                (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
          else false },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_2r])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])⟩
    all_goals
      intro _ target'
      refine ⟨{
        phi0 := fun c _ => if c.val = 0 then target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
                            else target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
        phik := fun k _ _ =>
          if k.val = 2 then xor (xor (target' ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
                                     (target' ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
                                (target' ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
          else false },
        fun k => by
          revert k
          refine fin3_cases
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum])
            (fun a b => by rw [fin1_eq a, fin1_eq b]; simp [starDiff, d4Indecs, repMk3, boolSum, xor_cancel_2r])⟩
  exact hcase j hj target

private theorem extZero_d4_of_true {i j : Fin 12} (h : d4ExtTable i j = true) :
    ExtZero (d4Indecs i) (d4Indecs j) := by
  exact @fin12_cases (fun x => d4ExtTable x j = true → ExtZero (d4Indecs x) (d4Indecs j))
    (fun _ => extZero_d4_0 (d4Indecs j))
    (fun _ => extZero_d4_1 (d4Indecs j))
    (fun _ => extZero_d4_2 (d4Indecs j))
    (fun _ => extZero_d4_3 (d4Indecs j))
    (fun h => extZero_d4_4 h)
    (fun h => extZero_d4_5 h)
    (fun h => extZero_d4_6 h)
    (fun h => extZero_d4_7 h)
    (fun h => extZero_d4_8 h)
    (fun h => extZero_d4_9 h)
    (fun h => extZero_d4_10 h)
    (fun h => extZero_d4_11 h)
    i h

private theorem not_extZero_d4_of_false {i j : Fin 12} (h : d4ExtTable i j = false) :
    ¬ ExtZero (d4Indecs i) (d4Indecs j) := by
  intro hex
  have hcase : ∀ (i0 j0 : Fin 12), d4ExtTable i0 j0 = false → ¬ ExtZero (d4Indecs i0) (d4Indecs j0) := by
    refine fin12_cases
      (fun _ h => by simp [d4ExtTable] at h)
      (fun _ h => by simp [d4ExtTable] at h)
      (fun _ h => by simp [d4ExtTable] at h)
      (fun _ h => by simp [d4ExtTable] at h)
      (fin12_cases
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0))
      (fin12_cases
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0))
      (fin12_cases
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun _ _ _ => true) with ⟨t, ht⟩; have h0 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h hex => by
          rcases hex (fun _ _ b => decide (b.val = 0)) with ⟨t, ht⟩
          have h0 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
          have h1 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
          simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1
          rw [h0] at h1; exact Bool.noConfusion h1))
      (fin12_cases
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 0)) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 0)) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
      (fin12_cases
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 0)) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h => absurd h (by decide))
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 0)) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
      (fin12_cases
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 1)) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 1)) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
      (fin12_cases
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 1)) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 1)) with ⟨t, ht⟩; have h0 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 0)) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h hex => by rcases hex (fun k _ _ => decide (k.val = 0)) with ⟨t, ht⟩; have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; have h1 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1; rw [h0] at h1; exact Bool.noConfusion h1)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h hex => by
          rcases hex (fun k _ b => decide (k.val = 2 ∧ b.val = 0)) with ⟨t, ht⟩
          have h01 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
          have h10 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
          have h20 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
          have h21 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
          simp [starDiff, d4Indecs, repMk3, boolSum] at h01 h10 h20 h21
          simp only [h01] at h21; simp [h10, h21] at h20))
      (fin12_cases
        (fun h hex => by
          rcases hex (fun k _ _ => decide (k.val = 2)) with ⟨t, ht⟩
          have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
          have h1 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
          have h2 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
          simp [starDiff, d4Indecs, repMk3, boolSum] at h0 h1 h2
          simp [h0, h1] at h2)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
  exact hcase i j h hex

private theorem d4_extZero_iff (i j : Fin 12) :
    ExtZero (d4Indecs i) (d4Indecs j) ↔ d4ExtTable i j = true := by
  constructor
  · intro hex
    cases h : d4ExtTable i j
    · exact absurd hex (not_extZero_d4_of_false h)
    · rfl
  · exact extZero_d4_of_true

/-! ### Enumeration of the 20 Tilting Modules of D_4 -/

private def tuple4 (a b c d : Fin 12) : Fin 4 → Fin 12
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private def d4TiltQuads (k : Fin 20) : Fin 4 → Fin 12 :=
  match k.val with
    | 0  => tuple4 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
    | 1  => tuple4 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨11, by decide⟩
    | 2  => tuple4 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨11, by decide⟩
    | 3  => tuple4 ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩ ⟨11, by decide⟩
    | 4  => tuple4 ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩
    | 5  => tuple4 ⟨1, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨11, by decide⟩
    | 6  => tuple4 ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨9, by decide⟩ ⟨11, by decide⟩
    | 7  => tuple4 ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨9, by decide⟩
    | 8  => tuple4 ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨9, by decide⟩ ⟨11, by decide⟩
    | 9  => tuple4 ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩
    | 10 => tuple4 ⟨3, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨11, by decide⟩
    | 11 => tuple4 ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨10, by decide⟩
    | 12 => tuple4 ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨10, by decide⟩
    | 13 => tuple4 ⟨4, by decide⟩ ⟨6, by decide⟩ ⟨8, by decide⟩ ⟨10, by decide⟩
    | 14 => tuple4 ⟨4, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨10, by decide⟩
    | 15 => tuple4 ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩
    | 16 => tuple4 ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩
    | 17 => tuple4 ⟨6, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩
    | 18 => tuple4 ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩
    | 19 => tuple4 ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨11, by decide⟩
    | _ => tuple4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩

private def d4QuadOk (a b c d : Fin 12) : Bool :=
  decide (a < b ∧ b < c ∧ c < d) &&
  d4ExtTable a a && d4ExtTable a b && d4ExtTable a c && d4ExtTable a d &&
  d4ExtTable b a && d4ExtTable b b && d4ExtTable b c && d4ExtTable b d &&
  d4ExtTable c a && d4ExtTable c b && d4ExtTable c c && d4ExtTable c d &&
  d4ExtTable d a && d4ExtTable d b && d4ExtTable d c && d4ExtTable d d

private def d4QuadMatches (a b c d : Fin 12) : Bool :=
  (List.finRange 20).any (fun k =>
    let q := d4TiltQuads k
    decide (q ⟨0, by decide⟩ = a ∧ q ⟨1, by decide⟩ = b ∧ q ⟨2, by decide⟩ = c ∧ q ⟨3, by decide⟩ = d))

private theorem d4_quad_complete :
    ∀ a b c d : Fin 12, d4QuadOk a b c d = true → d4QuadMatches a b c d = true := by
  decide

private theorem d4_tilt_valid (k : Fin 20) :
    (∀ i j : Fin 4, i < j → d4TiltQuads k i < d4TiltQuads k j) ∧
    (∀ i j : Fin 4, d4ExtTable (d4TiltQuads k i) (d4TiltQuads k j) = true) := by
  revert k; decide

private def d4Tilt (k : Fin 20) : TiltingTuple d4Indecs where
  summand := d4TiltQuads k
  strictMono := (d4_tilt_valid k).1
  noSelfExt := fun i j => (d4_extZero_iff _ _).mpr ((d4_tilt_valid k).2 i j)

private theorem d4_tilt_surj (T : TiltingTuple d4Indecs) : ∃ k : Fin 20, d4Tilt k = T := by
  have hok : d4QuadOk (T.summand ⟨0, by decide⟩) (T.summand ⟨1, by decide⟩)
      (T.summand ⟨2, by decide⟩) (T.summand ⟨3, by decide⟩) = true := by
    have h01 := T.strictMono ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have h12 := T.strictMono ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h23 := T.strictMono ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have he : ∀ i j : Fin 4, d4ExtTable (T.summand i) (T.summand j) = true :=
      fun i j => (d4_extZero_iff _ _).mp (T.noSelfExt i j)
    simp only [d4QuadOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12, h23⟩, he 0 0⟩, he 0 1⟩, he 0 2⟩, he 0 3⟩,
      he 1 0⟩, he 1 1⟩, he 1 2⟩, he 1 3⟩, he 2 0⟩, he 2 1⟩, he 2 2⟩, he 2 3⟩,
      he 3 0⟩, he 3 1⟩, he 3 2⟩, he 3 3⟩
  have hmatch := d4_quad_complete _ _ _ _ hok
  simp only [d4QuadMatches, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at hmatch
  rcases hmatch with ⟨k, h0, h1, h2, h3⟩
  refine ⟨k, tilings_ext (funext (fun i => ?_))⟩
  revert i; exact fin4_cases h0 h1 h2 h3

private def d4LeBool (k1 k2 : Fin 20) : Bool :=
  decide (∀ i j : Fin 4, d4ExtTable (d4TiltQuads k2 i) (d4TiltQuads k1 j) = true)

private theorem d4_le_iff (k1 k2 : Fin 20) :
    TiltingLe d4Indecs (d4Tilt k1) (d4Tilt k2) ↔ d4LeBool k1 k2 = true := by
  simp only [TiltingLe, d4LeBool, decide_eq_true_eq]
  constructor
  · intro h i j; exact (d4_extZero_iff _ _).mp (h i j)
  · intro h i j; exact (d4_extZero_iff _ _).mpr (h i j)

private theorem d4LeBool_refl : ∀ k : Fin 20, d4LeBool k k = true := by decide
private theorem d4LeBool_trans : ∀ k1 k2 k3 : Fin 20,
    d4LeBool k1 k2 = true → d4LeBool k2 k3 = true → d4LeBool k1 k3 = true := by decide
private theorem d4LeBool_antisym : ∀ k1 k2 : Fin 20,
    d4LeBool k1 k2 = true → d4LeBool k2 k1 = true → k1 = k2 := by decide
private theorem d4LeBool_top : ∀ k : Fin 20, d4LeBool k ⟨0, by decide⟩ = true := by decide
private theorem d4LeBool_bot : ∀ k : Fin 20, d4LeBool ⟨11, by decide⟩ k = true := by decide

private theorem d4Tilt_inj {k1 k2 : Fin 20} (h : d4Tilt k1 = d4Tilt k2) : k1 = k2 := by
  have hle1 : d4LeBool k1 k2 = true := (d4_le_iff k1 k2).mp (by rw [h]; exact (d4_le_iff k2 k2).mpr (d4LeBool_refl k2))
  have hle2 : d4LeBool k2 k1 = true := (d4_le_iff k2 k1).mp (by rw [← h]; exact (d4_le_iff k1 k1).mpr (d4LeBool_refl k1))
  exact d4LeBool_antisym k1 k2 hle1 hle2

private def d4Poset : BoundedPoset (TiltingTuple d4Indecs) where
  le := TiltingLe d4Indecs
  le_refl T := by
    rcases d4_tilt_surj T with ⟨k, rfl⟩
    exact (d4_le_iff k k).mpr (d4LeBool_refl k)
  le_trans T1 T2 T3 h12 h23 := by
    rcases d4_tilt_surj T1 with ⟨k1, rfl⟩
    rcases d4_tilt_surj T2 with ⟨k2, rfl⟩
    rcases d4_tilt_surj T3 with ⟨k3, rfl⟩
    exact (d4_le_iff k1 k3).mpr (d4LeBool_trans k1 k2 k3 ((d4_le_iff k1 k2).mp h12) ((d4_le_iff k2 k3).mp h23))
  le_antisym T1 T2 h12 h21 := by
    rcases d4_tilt_surj T1 with ⟨k1, rfl⟩
    rcases d4_tilt_surj T2 with ⟨k2, rfl⟩
    congr 1
    exact d4LeBool_antisym k1 k2 ((d4_le_iff k1 k2).mp h12) ((d4_le_iff k2 k1).mp h21)
  top := d4Tilt ⟨0, by decide⟩
  bot := d4Tilt ⟨11, by decide⟩
  top_isTop T := by
    rcases d4_tilt_surj T with ⟨k, rfl⟩
    exact (d4_le_iff k ⟨0, by decide⟩).mpr (d4LeBool_top k)
  bot_isBot T := by
    rcases d4_tilt_surj T with ⟨k, rfl⟩
    exact (d4_le_iff ⟨11, by decide⟩ k).mpr (d4LeBool_bot k)

private def isD4CoverBool (k1 k2 : Fin 20) : Bool :=
  d4LeBool k1 k2 && decide (k1 ≠ k2) &&
  (List.finRange 20).all (fun m => !(d4LeBool k1 m && d4LeBool m k2) || decide (m = k1 ∨ m = k2))

private theorem d4_cover_iff (k1 k2 : Fin 20) :
    IsCover d4Poset.toPosetData (d4Tilt k1) (d4Tilt k2) ↔ isD4CoverBool k1 k2 = true := by
  simp only [IsCover, d4Poset, d4_le_iff, isD4CoverBool, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · rintro ⟨h12, hne, hcov⟩
    refine ⟨⟨h12, fun heq => hne (by rw [heq])⟩, fun m => ?_⟩
    cases hm : d4LeBool k1 m && d4LeBool m k2
    · left; rfl
    · right
      simp only [Bool.and_eq_true] at hm
      rcases hcov (d4Tilt m) ((d4_le_iff k1 m).mpr hm.1) ((d4_le_iff m k2).mpr hm.2) with h | h
      · left; exact d4Tilt_inj h
      · right; exact d4Tilt_inj h
  · rintro ⟨⟨h12, hne⟩, hcov⟩
    refine ⟨h12, fun heq => hne (d4Tilt_inj heq), fun z h1z hz2 => ?_⟩
    rcases d4_tilt_surj z with ⟨m, rfl⟩
    have hm := hcov m
    have h1m : d4LeBool k1 m = true := (d4_le_iff k1 m).mp h1z
    have hm2 : d4LeBool m k2 = true := (d4_le_iff m k2).mp hz2
    rcases hm with hfalse | (rfl | rfl)
    · simp [h1m, hm2] at hfalse
    · left; rfl
    · right; rfl

private theorem d4_lowerTop_char (k : Fin 20) :
    isD4CoverBool k ⟨0, by decide⟩ = true ↔ k = ⟨1, by decide⟩ := by
  revert k; decide

private theorem d4_upperBot_char (k : Fin 20) :
    isD4CoverBool ⟨11, by decide⟩ k = true ↔
      k = ⟨12, by decide⟩ ∨ k = ⟨13, by decide⟩ ∨ k = ⟨15, by decide⟩ := by
  revert k; decide

private theorem d4_witness :
    ∃ P : BoundedPoset (TiltingTuple d4Indecs),
      (∀ T1 T2 : TiltingTuple d4Indecs, P.le T1 T2 ↔ TiltingLe d4Indecs T1 T2) ∧
      P.top.summand = (fun | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩) ∧
      P.bot.summand = (fun | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨5, by decide⟩ | ⟨2, _⟩ => ⟨6, by decide⟩ | ⟨3, _⟩ => ⟨10, by decide⟩) ∧
      (∃ (lTop uBot : List (TiltingTuple d4Indecs)),
        lTop.Nodup ∧ uBot.Nodup ∧
        (∀ x, x ∈ lTop ↔ IsCover P.toPosetData x P.top) ∧
        (∀ y, y ∈ uBot ↔ IsCover P.toPosetData P.bot y) ∧
        lTop.length = 1 ∧ uBot.length = 3) ∧
      ¬ ∃ φ : TiltingTuple d4Indecs → TiltingTuple d4Indecs, IsAntiAut P.toPosetData φ := by
  let lTop : List (TiltingTuple d4Indecs) := [d4Tilt ⟨1, by decide⟩]
  let uBot : List (TiltingTuple d4Indecs) := [d4Tilt ⟨12, by decide⟩, d4Tilt ⟨13, by decide⟩, d4Tilt ⟨15, by decide⟩]
  have hlTop_nd : lTop.Nodup := (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
  have huBot_nd : uBot.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact absurd (d4Tilt_inj h) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact absurd (d4Tilt_inj h) (by decide)
  have hlTop_iff : ∀ x, x ∈ lTop ↔ IsCover d4Poset.toPosetData x d4Poset.top := by
    intro x
    rcases d4_tilt_surj x with ⟨k, rfl⟩
    change d4Tilt k ∈ lTop ↔ IsCover d4Poset.toPosetData (d4Tilt k) (d4Tilt ⟨0, by decide⟩)
    rw [d4_cover_iff, d4_lowerTop_char]
    simp only [lTop, List.mem_singleton]
    exact ⟨fun h => d4Tilt_inj h, fun h => by rw [h]⟩
  have huBot_iff : ∀ y, y ∈ uBot ↔ IsCover d4Poset.toPosetData d4Poset.bot y := by
    intro y
    rcases d4_tilt_surj y with ⟨k, rfl⟩
    change d4Tilt k ∈ uBot ↔ IsCover d4Poset.toPosetData (d4Tilt ⟨11, by decide⟩) (d4Tilt k)
    rw [d4_cover_iff, d4_upperBot_char]
    simp only [uBot, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h)
      · left; exact d4Tilt_inj h
      · right; left; exact d4Tilt_inj h
      · right; right; exact d4Tilt_inj h
    · rintro (rfl | rfl | rfl)
      · left; rfl
      · right; left; rfl
      · right; right; rfl
  have hobs := (antiAut_cover_obstruction d4Poset lTop uBot hlTop_nd huBot_nd hlTop_iff huBot_iff).2 (by decide)
  refine ⟨d4Poset, fun _ _ => Iff.rfl, ?_, ?_, ⟨lTop, uBot, hlTop_nd, huBot_nd, hlTop_iff, huBot_iff, rfl, rfl⟩, hobs⟩
  · funext i; revert i; exact fin4_cases rfl rfl rfl rfl
  · funext i; revert i; exact fin4_cases rfl rfl rfl rfl

/-! ## Section 3: Coupled Positive Contrast for A_2 (m = 1) -/

private def a2ExtTable : Fin 3 → Fin 3 → Bool
  | ⟨0, _⟩, _ => true
  | ⟨1, _⟩, _ => true
  | ⟨2, _⟩, j => decide (j.val ≠ 0)

private theorem a2_extZero_iff (i j : Fin 3) :
    ExtZero (a2Indecs i) (a2Indecs j) ↔ a2ExtTable i j = true := by
  have hcase : ∀ i0 j0 : Fin 3, ExtZero (a2Indecs i0) (a2Indecs j0) ↔ a2ExtTable i0 j0 = true := by
    refine fin3_cases
      (fun _ => by
        simp only [a2ExtTable, iff_true]
        intro _; exact ⟨{ phi0 := fun _ _ => false, phik := fun _ a => a.elim0 }, fun _ a => a.elim0⟩)
      (fun _ => by
        simp only [a2ExtTable, iff_true]
        intro target
        refine ⟨{ phi0 := fun _ b => target ⟨0, by decide⟩ ⟨0, by decide⟩ b,
                  phik := fun _ _ _ => false }, fun k a b => ?_⟩
        rw [fin1_eq k, fin1_eq a]; simp [starDiff, a2Indecs, repMk1, boolSum, boolSum_false])
      (fin3_cases
        (by
          simp [a2ExtTable]
          intro hex
          rcases hex (fun _ _ _ => true) with ⟨t, ht⟩
          have h0 := ht ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
          simp [starDiff, a2Indecs, repMk1, boolSum] at h0)
        (by
          simp [a2ExtTable]
          intro target
          refine ⟨{ phi0 := fun x => x.elim0,
                    phik := fun _ _ _ => target ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ },
                  fun k a b => ?_⟩
          rw [fin1_eq k, fin1_eq a, fin1_eq b]; simp [starDiff, a2Indecs, repMk1, boolSum])
        (by
          simp [a2ExtTable]
          intro _
          exact ⟨{ phi0 := fun x => x.elim0, phik := fun _ _ _ => false }, fun _ _ b => b.elim0⟩))
  exact hcase i j

private def a2Pair (a b : Fin 3) : Fin 2 → Fin 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def a2Tilt (k : Fin 2) : TiltingTuple a2Indecs where
  summand := if k.val = 0 then a2Pair ⟨0, by decide⟩ ⟨1, by decide⟩ else a2Pair ⟨1, by decide⟩ ⟨2, by decide⟩
  strictMono := by revert k; decide
  noSelfExt := fun i j => (a2_extZero_iff _ _).mpr (by revert k i j; decide)

private theorem a2_tilt_surj (T : TiltingTuple a2Indecs) : ∃ k : Fin 2, a2Tilt k = T := by
  have h01 := T.strictMono ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have he := (a2_extZero_iff _ _).mp (T.noSelfExt ⟨1, by decide⟩ ⟨0, by decide⟩)
  have hsub : ∀ a b : Fin 3, T.summand ⟨0, by decide⟩ = a → T.summand ⟨1, by decide⟩ = b →
      a < b → a2ExtTable b a = true → ∃ k : Fin 2, a2Tilt k = T := by
    refine fin3_cases
      (fin3_cases
        (fun _ _ h _ => absurd h (by decide))
        (fun h0 h1 _ _ => ⟨⟨0, by decide⟩, tilings_ext (funext (fin2_cases h0.symm h1.symm))⟩)
        (fun _ _ _ h => absurd h (by decide)))
      (fin3_cases
        (fun _ _ h _ => absurd h (by decide))
        (fun _ _ h _ => absurd h (by decide))
        (fun h0 h1 _ _ => ⟨⟨1, by decide⟩, tilings_ext (funext (fin2_cases h0.symm h1.symm))⟩))
      (fin3_cases
        (fun _ _ h _ => absurd h (by decide))
        (fun _ _ h _ => absurd h (by decide))
        (fun _ _ h _ => absurd h (by decide)))
  exact hsub _ _ rfl rfl h01 he

private def a2LeBool (k1 k2 : Fin 2) : Bool :=
  k1.val ≥ k2.val

private theorem a2_le_iff (k1 k2 : Fin 2) :
    TiltingLe a2Indecs (a2Tilt k1) (a2Tilt k2) ↔ a2LeBool k1 k2 = true := by
  simp only [TiltingLe, a2LeBool]
  constructor
  · intro h
    have h0 := (a2_extZero_iff _ _).mp (h ⟨1, by decide⟩ ⟨0, by decide⟩)
    clear h; revert k1 k2 h0; decide
  · intro h i j
    apply (a2_extZero_iff _ _).mpr
    revert k1 k2 i j h; decide

private theorem a2Tilt_inj {k1 k2 : Fin 2} (h : a2Tilt k1 = a2Tilt k2) : k1 = k2 := by
  have h0 := congrArg (fun T => (T.summand ⟨0, by decide⟩).val) h
  clear h; revert k1 k2 h0; decide

private def a2Poset : BoundedPoset (TiltingTuple a2Indecs) where
  le := TiltingLe a2Indecs
  le_refl T := by
    rcases a2_tilt_surj T with ⟨k, rfl⟩
    exact (a2_le_iff k k).mpr (by revert k; decide)
  le_trans T1 T2 T3 h12 h23 := by
    rcases a2_tilt_surj T1 with ⟨k1, rfl⟩
    rcases a2_tilt_surj T2 with ⟨k2, rfl⟩
    rcases a2_tilt_surj T3 with ⟨k3, rfl⟩
    have h1 := (a2_le_iff k1 k2).mp h12
    have h2 := (a2_le_iff k2 k3).mp h23
    clear h12 h23
    exact (a2_le_iff k1 k3).mpr (by revert k1 k2 k3 h1 h2; decide)
  le_antisym T1 T2 h12 h21 := by
    rcases a2_tilt_surj T1 with ⟨k1, rfl⟩
    rcases a2_tilt_surj T2 with ⟨k2, rfl⟩
    have h1 := (a2_le_iff k1 k2).mp h12
    have h2 := (a2_le_iff k2 k1).mp h21
    clear h12 h21
    congr 1
    revert k1 k2 h1 h2; decide
  top := a2Tilt ⟨0, by decide⟩
  bot := a2Tilt ⟨1, by decide⟩
  top_isTop T := by
    rcases a2_tilt_surj T with ⟨k, rfl⟩
    exact (a2_le_iff k ⟨0, by decide⟩).mpr (by revert k; decide)
  bot_isBot T := by
    rcases a2_tilt_surj T with ⟨k, rfl⟩
    exact (a2_le_iff ⟨1, by decide⟩ k).mpr (by revert k; decide)

private theorem a2_witness :
    ∃ P : BoundedPoset (TiltingTuple a2Indecs),
      (∀ T1 T2 : TiltingTuple a2Indecs, P.le T1 T2 ↔ TiltingLe a2Indecs T1 T2) ∧
      P.top.summand = (fun | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩) ∧
      P.bot.summand = (fun | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩) ∧
      P.top ≠ P.bot ∧
      ∃ φ : TiltingTuple a2Indecs → TiltingTuple a2Indecs,
        IsAntiAut P.toPosetData φ ∧ φ P.top = P.bot ∧ φ P.bot = P.top := by
  let φ : TiltingTuple a2Indecs → TiltingTuple a2Indecs := fun T =>
    if (T.summand ⟨0, by decide⟩).val = 0 then a2Tilt ⟨1, by decide⟩ else a2Tilt ⟨0, by decide⟩
  have hφ_eval0 : φ (a2Tilt ⟨0, by decide⟩) = a2Tilt ⟨1, by decide⟩ := rfl
  have hφ_eval1 : φ (a2Tilt ⟨1, by decide⟩) = a2Tilt ⟨0, by decide⟩ := rfl
  have hφ_invol : ∀ T, φ (φ T) = T := by
    intro T
    rcases a2_tilt_surj T with ⟨k, rfl⟩
    revert k; exact fin2_cases rfl rfl
  have hφ_anti : ∀ T1 T2, a2Poset.le T1 T2 ↔ a2Poset.le (φ T2) (φ T1) := by
    intro T1 T2
    rcases a2_tilt_surj T1 with ⟨k1, rfl⟩
    rcases a2_tilt_surj T2 with ⟨k2, rfl⟩
    change TiltingLe a2Indecs (a2Tilt k1) (a2Tilt k2) ↔
      TiltingLe a2Indecs (φ (a2Tilt k2)) (φ (a2Tilt k1))
    have hcase : ∀ a b : Fin 2, TiltingLe a2Indecs (a2Tilt a) (a2Tilt b) ↔
        TiltingLe a2Indecs (φ (a2Tilt b)) (φ (a2Tilt a)) := by
      refine fin2_cases
        (fin2_cases
          (by simp only [hφ_eval0, a2_le_iff]; decide)
          (by simp only [hφ_eval0, hφ_eval1, a2_le_iff]))
        (fin2_cases
          (by simp only [hφ_eval0, hφ_eval1, a2_le_iff])
          (by simp only [hφ_eval1, a2_le_iff]; decide))
    exact hcase k1 k2
  refine ⟨a2Poset, fun _ _ => Iff.rfl, ?_, ?_, fun h => absurd (a2Tilt_inj h) (by decide),
    φ, ⟨⟨fun a b h => by rw [← hφ_invol a, h, hφ_invol b], fun T => ⟨φ T, hφ_invol T⟩⟩, hφ_anti⟩,
    hφ_eval0, hφ_eval1⟩
  · funext i; revert i; exact fin2_cases rfl rfl
  · funext i; revert i; exact fin2_cases rfl rfl

end OMA.S_mo_285738.Proof

theorem OMA.solution : type_of% @OMA.S_mo_285738.main :=
  ⟨fun P l u h1 h2 hi hu => OMA.S_mo_285738.Proof.antiAut_cover_obstruction P l u h1 h2 hi hu,
   OMA.S_mo_285738.Proof.d4_witness,
   OMA.S_mo_285738.Proof.a2_witness⟩
