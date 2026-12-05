import OMAStatements.S_mo_331815
import Mathlib

/-!
Induction on the dimension. `radiusCoords m` is exactly the set of integers `a` with
`a.natAbs ^ 2 ≤ m`. A point of the ball in dimension `n + 1` is a first coordinate `a` in
`radiusCoords m` together with a point of the ball in dimension `n` of squared radius
`m - a.natAbs ^ 2` (via `Fin.cons` / `Fin.tail`), so the ball is a finite sigma type whose
cardinality is the recursive sum `ballCount (n + 1) m`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331815.main := by
  have hmem : ∀ (m : ℕ) (a : ℤ), a ∈ OMA.S_mo_331815.radiusCoords m ↔ a.natAbs ^ 2 ≤ m := by
    intro m a
    rw [← Nat.le_sqrt']
    simp only [OMA.S_mo_331815.radiusCoords, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      show ((i : ℤ) - m.sqrt).natAbs ≤ m.sqrt
      omega
    · intro h
      exact ⟨(a + m.sqrt).toNat, by omega, show ((a + m.sqrt).toNat : ℤ) - m.sqrt = a by omega⟩
  have key : ∀ n m, Finite {x : Fin n → ℤ // ∑ i, (x i).natAbs ^ 2 ≤ m} ∧
      Nat.card {x : Fin n → ℤ // ∑ i, (x i).natAbs ^ 2 ≤ m} = OMA.S_mo_331815.ballCount n m := by
    intro n
    induction n with
    | zero =>
      intro m
      have hsub : Subsingleton {x : Fin 0 → ℤ // ∑ i, (x i).natAbs ^ 2 ≤ m} :=
        ⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩
      have hne : Nonempty {x : Fin 0 → ℤ // ∑ i, (x i).natAbs ^ 2 ≤ m} :=
        ⟨⟨fun i => i.elim0, by simp⟩⟩
      exact ⟨Finite.of_subsingleton, (Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩).trans rfl⟩
    | succ n ih =>
      intro m
      let e : {x : Fin (n + 1) → ℤ // ∑ i, (x i).natAbs ^ 2 ≤ m} ≃
          Σ a : ↥(OMA.S_mo_331815.radiusCoords m),
            {x : Fin n → ℤ // ∑ i, (x i).natAbs ^ 2 ≤ m - (a : ℤ).natAbs ^ 2} :=
        { toFun := fun x => ⟨⟨x.1 0, (hmem m _).mpr (by
              have h : ∑ i, (x.1 i).natAbs ^ 2 ≤ m := x.2
              rw [Fin.sum_univ_succ] at h
              omega)⟩,
            ⟨Fin.tail x.1, by
              have h : ∑ i, (x.1 i).natAbs ^ 2 ≤ m := x.2
              rw [Fin.sum_univ_succ] at h
              show ∑ i : Fin n, (x.1 i.succ).natAbs ^ 2 ≤ m - (x.1 0).natAbs ^ 2
              omega⟩⟩
          invFun := fun y => ⟨Fin.cons y.1.1 y.2.1, by
              have h1 := (hmem m _).mp y.1.2
              have h2 : ∑ i, (y.2.1 i).natAbs ^ 2 ≤ m - (y.1 : ℤ).natAbs ^ 2 := y.2.2
              simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
              omega⟩
          left_inv := fun x => Subtype.ext (Fin.cons_self_tail x.1)
          right_inv := fun y =>
            Sigma.subtype_ext (Subtype.ext (Fin.cons_zero (α := fun _ => ℤ) y.1.1 y.2.1))
              (Fin.tail_cons (α := fun _ => ℤ) y.1.1 y.2.1) }
      have hfin : ∀ a : ↥(OMA.S_mo_331815.radiusCoords m),
          Finite {x : Fin n → ℤ // ∑ i, (x i).natAbs ^ 2 ≤ m - (a : ℤ).natAbs ^ 2} :=
        fun a => (ih _).1
      have ih2 : ∀ k, Nat.card {x : Fin n → ℤ // ∑ i, (x i).natAbs ^ 2 ≤ k} =
          OMA.S_mo_331815.ballCount n k := fun k => (ih k).2
      refine ⟨Finite.of_equiv _ e.symm, ?_⟩
      rw [Nat.card_congr e, Nat.card_sigma]
      simp only [ih2]
      exact (Finset.sum_coe_sort (s := OMA.S_mo_331815.radiusCoords m)
        (f := fun a => OMA.S_mo_331815.ballCount n (m - a.natAbs ^ 2))).trans rfl
  intro n m
  obtain ⟨h1, h2⟩ := key n m
  exact ⟨@nonempty_fintype _ h1, h2⟩
