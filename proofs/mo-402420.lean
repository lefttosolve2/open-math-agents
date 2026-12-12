import OMAStatements.S_mo_402420

namespace OMA.P_mo_402420

open OMA.S_mo_402420

/-! ### Part 1: Genus `0` explicit Mittag-Leffler decomposition on `ℙ¹` -/

private theorem mlOmit_eq_mlSum (a0 : Rat) :
    ∀ ps : List (Rat × Rat), (∀ p ∈ ps, p.1 ≠ a0) → ∀ z : Rat, mlOmit a0 ps z = mlSum ps z
  | [], _, _ => rfl
  | (a, c) :: rest, hne, z => by
    have ha : a ≠ a0 := hne (a, c) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 ≠ a0 := fun p hp => hne p (List.mem_cons_of_mem _ hp)
    unfold mlOmit mlSum
    rw [if_neg ha, mlOmit_eq_mlSum a0 rest hrest z]

private theorem mlSum_split :
    ∀ ps : List (Rat × Rat), distinctPoles ps →
      ∀ a0 c0 : Rat, (a0, c0) ∈ ps → ∀ z : Rat,
        mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z
  | [], _, _, _, hmem, _ => nomatch hmem
  | (a, c) :: rest, ⟨hne, hdist⟩, a0, c0, hmem, z => by
    cases hmem with
    | head =>
      unfold mlSum mlOmit
      rw [if_pos rfl, mlOmit_eq_mlSum a rest hne z]
    | tail _ hmem_rest =>
      have ha_ne : a ≠ a0 := fun h => hne (a0, c0) hmem_rest h.symm
      unfold mlSum mlOmit
      rw [if_neg ha_ne, mlSum_split rest hdist a0 c0 hmem_rest z]
      rw [← Rat.add_assoc, Rat.add_comm (c / (z - a)) (c0 / (z - a0)), Rat.add_assoc]

private theorem genus0_mittag_leffler :
    (∀ ps : List (Rat × Rat), distinctPoles ps →
      ∀ a0 c0 : Rat, (a0, c0) ∈ ps → ∀ z : Rat,
        mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z) ∧
    (∀ ps : List (Rat × Rat), distinctPoles ps →
      ∀ a0 c0 : Rat, (a0, c0) ∈ ps →
        ∀ p ∈ ps, p.1 ≠ a0 → a0 - p.1 ≠ 0) := by
  refine ⟨mlSum_split, fun _ _ a0 _ _ p _ hne hsub => hne ?_⟩
  have h1 : a0 - p.1 + p.1 = 0 + p.1 := congrArg (· + p.1) hsub
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
  exact h1.symm

/-! ### Part 2: Genus `1` explicit Weierstrass `ζ`-periodicity criterion -/

private theorem genus1_weierstrass :
    (∀ ω1 ω2 η1 η2 : Int, η1 * ω2 - η2 * ω1 ≠ 0 →
      ∀ cs : List Int,
        (sumInt cs * η1 = 0 ∧ sumInt cs * η2 = 0) ↔ sumInt cs = 0) ∧
    (∀ c : Int, c ≠ 0 → sumInt [c] ≠ 0) ∧
    (∀ c : Int, sumInt [c, -c] = 0) := by
  refine ⟨fun ω1 ω2 η1 η2 hleg cs => ?_, fun c hc => ?_, fun c => ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      cases Int.mul_eq_zero.mp h1 with
      | inl hs => exact hs
      | inr hη1 =>
        cases Int.mul_eq_zero.mp h2 with
        | inl hs => exact hs
        | inr hη2 =>
          rw [hη1, hη2, Int.zero_mul, Int.zero_mul] at hleg
          exact False.elim (hleg rfl)
    · intro hs
      rw [hs, Int.zero_mul, Int.zero_mul]
      exact ⟨rfl, rfl⟩
  · simp only [sumInt]
    omega
  · simp only [sumInt]
    omega

/-! ### Part 3: General genus `g` Hodge orthogonality equivalence -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    exact Int.natCast_nonneg _

private theorem dotG_nonneg : ∀ (g : Nat) (h : Fin g → Int), 0 ≤ dotG g h h
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    unfold dotG
    have h1 := sq_nonneg (h ⟨k, Nat.lt_succ_self k⟩)
    have h2 := dotG_nonneg k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    omega

private theorem dotG_zero_left :
    ∀ (g : Nat) (h ω : Fin g → Int), (∀ i : Fin g, h i = 0) → dotG g h ω = 0
  | 0, _, _, _ => rfl
  | k + 1, h, ω, hz => by
    unfold dotG
    rw [hz ⟨k, Nat.lt_succ_self k⟩, Int.zero_mul, Int.zero_add]
    exact dotG_zero_left k
      (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => ω ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => hz ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

private theorem dotG_eq_zero_iff :
    ∀ (g : Nat) (h : Fin g → Int), dotG g h h = 0 ↔ ∀ i : Fin g, h i = 0
  | 0, h => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | k + 1, h => by
    constructor
    · intro hdot i
      unfold dotG at hdot
      have h1 := sq_nonneg (h ⟨k, Nat.lt_succ_self k⟩)
      have h2 := dotG_nonneg k (fun j => h ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      have hsq0 : h ⟨k, Nat.lt_succ_self k⟩ * h ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
      have hrest0 : dotG k (fun j => h ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          (fun j => h ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = 0 := by omega
      have hk0 : h ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        cases Int.mul_eq_zero.mp hsq0 with
        | inl hx => exact hx
        | inr hx => exact hx
      have hih := (dotG_eq_zero_iff k (fun j => h ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).mp hrest0
      by_cases hilt : i.1 < k
      · exact hih ⟨i.1, hilt⟩
      · have hi_eq : i.1 = k := by have := i.2; omega
        have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi_eq
        rw [hieq]
        exact hk0
    · intro hz
      exact dotG_zero_left (k + 1) h h hz

private theorem hodge_orthogonality :
    (∀ g : Nat, ∀ h : Fin g → Int, 0 ≤ dotG g h h) ∧
    (∀ g : Nat, ∀ h : Fin g → Int, dotG g h h = 0 ↔ ∀ i : Fin g, h i = 0) ∧
    (∀ g : Nat, ∀ h : Fin g → Int,
      (∀ ω : Fin g → Int, dotG g h ω = 0) ↔ ∀ i : Fin g, h i = 0) := by
  refine ⟨dotG_nonneg, dotG_eq_zero_iff, fun g h => ?_⟩
  constructor
  · intro horth
    exact (dotG_eq_zero_iff g h).mp (horth h)
  · intro hz ω
    exact dotG_zero_left g h ω hz

end OMA.P_mo_402420

open OMA.S_mo_402420 OMA.P_mo_402420 in
theorem OMA.solution : type_of% @OMA.S_mo_402420.main :=
  ⟨genus0_mittag_leffler,
   genus1_weierstrass,
   hodge_orthogonality⟩
