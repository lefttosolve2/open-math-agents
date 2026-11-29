import OMAStatements.S_mo_488236

/-!
# Disproof of Trivial quandle covers (Question 1)

We disprove the converse asked in MathOverflow question 488236: two quandle cocycles `β, β'`
with values in `Sym(S)` can yield isomorphic quandle extensions `Q ×_β S ≅ Q ×_{β'} S` without
being cohomologous.

Counterexample: take `Q = Fin 2`, `S = Fin 2`, and the trivial quandle `op x y = y`. Define
`β x y = swap 0 1` iff `(x, y) = (0, 1)` (else `1`), and `β' x y = swap 0 1` iff `(x, y) = (1, 0)`
(else `1`). Swapping the two elements of `Q` while fixing `S` gives an isomorphism
`Q ×_β S ≃ Q ×_{β'} S`, whereas any coboundary `γ` would conjugate `β 0 1 = swap 0 1` to
`β' 0 1 = 1`, which is impossible.
-/

open OMA.S_mo_488236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488236.main) := by
  intro hmain
  let op : Fin 2 → Fin 2 → Fin 2 := fun _ y => y
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let β : Fin 2 → Fin 2 → Equiv.Perm (Fin 2) := fun x y => if x = 0 ∧ y = 1 then s else 1
  let β' : Fin 2 → Fin 2 → Equiv.Perm (Fin 2) := fun x y => if x = 1 ∧ y = 0 then s else 1
  have hop : IsQuandle op := ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => Function.bijective_id⟩
  have hβ : IsCocycle op β := by
    refine ⟨fun x y z => ?_, fun x => ?_⟩
    · ext a
      match x, y, z, a with
      | 0, 0, 0, 0 | 0, 0, 0, 1 | 0, 0, 1, 0 | 0, 0, 1, 1
      | 0, 1, 0, 0 | 0, 1, 0, 1 | 0, 1, 1, 0 | 0, 1, 1, 1
      | 1, 0, 0, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 | 1, 0, 1, 1
      | 1, 1, 0, 0 | 1, 1, 0, 1 | 1, 1, 1, 0 | 1, 1, 1, 1 => rfl
    · match x with
      | 0 | 1 => rfl
  have hβ' : IsCocycle op β' := by
    refine ⟨fun x y z => ?_, fun x => ?_⟩
    · ext a
      match x, y, z, a with
      | 0, 0, 0, 0 | 0, 0, 0, 1 | 0, 0, 1, 0 | 0, 0, 1, 1
      | 0, 1, 0, 0 | 0, 1, 0, 1 | 0, 1, 1, 0 | 0, 1, 1, 1
      | 1, 0, 0, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 | 1, 0, 1, 1
      | 1, 1, 0, 0 | 1, 1, 0, 1 | 1, 1, 1, 0 | 1, 1, 1, 1 => rfl
    · match x with
      | 0 | 1 => rfl
  have hiso : ∃ φ : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2,
      ∀ p q, φ (ext op β p q) = ext op β' (φ p) (φ q) := by
    refine ⟨Equiv.prodCongr s (Equiv.refl (Fin 2)), ?_⟩
    rintro ⟨x, a⟩ ⟨y, b⟩
    match x, a, y, b with
    | 0, 0, 0, 0 | 0, 0, 0, 1 | 0, 0, 1, 0 | 0, 0, 1, 1
    | 0, 1, 0, 0 | 0, 1, 0, 1 | 0, 1, 1, 0 | 0, 1, 1, 1
    | 1, 0, 0, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 | 1, 0, 1, 1
    | 1, 1, 0, 0 | 1, 1, 0, 1 | 1, 1, 1, 0 | 1, 1, 1, 1 => rfl
  rcases hmain (Fin 2) (Fin 2) op hop β β' hβ hβ' hiso with ⟨γ, hγ⟩
  have h01 : (1 : Equiv.Perm (Fin 2)) = γ 1 * s * (γ 1)⁻¹ := by
    simpa [op, β, β'] using hγ 0 1
  have h := congrArg (fun f : Equiv.Perm (Fin 2) => f (γ 1 0)) h01
  simp [Equiv.Perm.mul_apply, s] at h
