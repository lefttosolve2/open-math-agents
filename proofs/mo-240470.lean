import OMAStatements.S_mo_240470

open OMA.S_mo_240470
open scoped BigOperators

open MulAction

private theorem action_bound {H X A : Type} [Group H] [Fintype H] [Fintype X] [Fintype A]
    [MulAction H X] [FaithfulSMul H X] (comm : ∀ g h : H, g * h = h * g)
    (a : A ↪ X) (fixed : ∀ g : H, ∀ i, g • a i = a i) :
    Fintype.card H ≤ 2 ^ (Fintype.card X - Fintype.card A) := by
  classical
  let Q := orbitRel.Quotient H X
  let _ : Fintype Q := Fintype.ofFinite _
  let Y (q : Q) := orbit H q.out
  let _ (q : Q) : Fintype (Y q) := Fintype.ofFinite _
  let ρ (g : H) (q : Q) : Y q := ⟨g • q.out, ⟨g, rfl⟩⟩
  have hinj : Function.Injective ρ := by
    intro g h he
    apply eq_of_smul_eq_smul (α := X)
    intro x
    let q : Q := Quotient.mk'' x
    have hx : x ∈ orbit H q.out := by
      rw [← orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq']
      exact orbitRel.Quotient.mem_orbit.mpr rfl
    obtain ⟨k, hk⟩ := hx
    have eq : g • q.out = h • q.out := congrArg Subtype.val (congrFun he q)
    calc
      g • x = g • k • q.out := congrArg (g • ·) hk.symm
      _ = k • g • q.out := by rw [← mul_smul, comm g k, mul_smul]
      _ = k • h • q.out := congrArg (k • ·) eq
      _ = h • k • q.out := by rw [← mul_smul, comm k h, mul_smul]
      _ = h • x := congrArg (h • ·) hk
  have ha : Fintype.card A ≤ Fintype.card Q := by
    apply Fintype.card_le_of_injective (fun i => (Quotient.mk'' (a i) : Q))
    intro i j h
    obtain ⟨g, hg⟩ := Quotient.exact' h
    exact a.injective (hg.symm.trans (fixed g j))
  have hsum : (∑ q : Q, Fintype.card (Y q)) = Fintype.card X := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (selfEquivSigmaOrbits H X)).symm
  have hp (q : Q) : 0 < Fintype.card (Y q) := by
    have : Nonempty (Y q) := ⟨⟨q.out, mem_orbit_self _⟩⟩
    exact Fintype.card_pos
  have hexp : (∑ q : Q, (Fintype.card (Y q) - 1)) ≤ Fintype.card X - Fintype.card A := by
    have h : (∑ q : Q, (Fintype.card (Y q) - 1)) + Fintype.card Q = Fintype.card X := by
      have hq : (∑ _q : Q, (1 : ℕ)) = Fintype.card Q := by simp
      rw [← hsum, ← hq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (hp q)
    omega
  calc
    _ ≤ Fintype.card ((q : Q) → Y q) := Fintype.card_le_of_injective ρ hinj
    _ = ∏ q : Q, Fintype.card (Y q) := Fintype.card_pi
    _ ≤ ∏ q : Q, 2 ^ (Fintype.card (Y q) - 1) := by
      apply Finset.prod_le_prod'
      intro q _
      have h := Nat.lt_two_pow_self (n := Fintype.card (Y q) - 1)
      omega
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right (by decide) hexp

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  intro m n hmn G hG
  classical
  let _ : Fintype G := Fintype.ofFinite _
  let a : Fin m ↪ Fin n := ⟨Fin.castLE hmn.le, Fin.castLE_injective hmn.le⟩
  let H := stabilizer G (a : Fin m → Fin n)
  let _ : Fintype (orbit G (a : Fin m → Fin n)) := Fintype.ofFinite _
  have fixed (g : H) (i : Fin m) : g • a i = a i :=
    congrFun (mem_stabilizer_iff.mp g.property) i
  have comm (g h : H) : g * h = h * g := by
    apply Subtype.ext
    exact hG a g.val h.val (fixed g) (fixed h)
  have faithful : FaithfulSMul H (Fin n) := by
    constructor
    intro g h eq
    apply Subtype.ext
    apply Subtype.ext
    exact Equiv.ext eq
  have hH := action_bound comm a fixed
  have hO : Fintype.card (orbit G (a : Fin m → Fin n)) ≤ n ^ m := by
    simpa using Fintype.card_le_of_injective _ (Subtype.val_injective :
      Function.Injective (Subtype.val : orbit G (a : Fin m → Fin n) → (Fin m → Fin n)))
  have hH' : Nat.card H ≤ 2 ^ (n - m) := by
    rw [Nat.card_eq_fintype_card]
    simpa using hH
  rw [Nat.card_eq_fintype_card,
    ← card_orbit_mul_card_stabilizer_eq_card_group G (a : Fin m → Fin n)]
  apply Nat.mul_le_mul hO
  rw [← Nat.card_eq_fintype_card]
  exact hH'
