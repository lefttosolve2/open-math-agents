import OMAStatements.S_mo_113783

-- Credit: @sunidhiashtekar.
-- The orbit-to-group-order theorem is from @Oceanswave, PR #188233.

namespace OMA.R_mo_113783_R2

-- Three marked generators determine every homomorphism out of their subgroup.
private theorem orbit_bound (a b c : Equiv.Perm ℤ) (m : ℕ)
    (K := Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ))) [Finite K]
    (hK : K = Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ)))
    (horb : ∀ x : ℤ, Nat.card (MulAction.orbit K x) ≤ m) :
    Nat.card K ≤ m.factorial ^ (m.factorial ^ 3) := by
  classical
  subst K
  let S := ({a,b,c} : Set (Equiv.Perm ℤ))
  let K := Subgroup.closure S
  let T := Equiv.Perm (Fin m)
  have ha : a ∈ K := Subgroup.subset_closure (by simp [S])
  have hb : b ∈ K := Subgroup.subset_closure (by simp [S])
  have hc : c ∈ K := Subgroup.subset_closure (by simp [S])
  let evalGen (ρ : K →* T) : T × T × T := (ρ ⟨a,ha⟩,ρ ⟨b,hb⟩,ρ ⟨c,hc⟩)
  have inj : Function.Injective evalGen := by
    intro ρ σ heq
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg (fun t : T × T × T => t.2.1) heq
    have h₃ := congrArg (fun t : T × T × T => t.2.2) heq
    ext ⟨v,hv⟩ : 1
    apply Subgroup.closure_induction (p := fun v hv => ρ ⟨v,hv⟩ = σ ⟨v,hv⟩) _ _ _ _ hv
    · intro v hv
      rcases hv with rfl|rfl|hv
      · exact h₁
      · exact h₂
      · change v = c at hv
        subst v
        exact h₃
    · exact (map_one ρ).trans (map_one σ).symm
    · intro x y hx hy h₁ h₂
      exact (map_mul ρ ⟨x,hx⟩ ⟨y,hy⟩).trans <| (congrArg₂ (· * ·) h₁ h₂).trans (map_mul σ _ _).symm
    · intro x hx ih
      exact (map_inv ρ ⟨x,hx⟩).trans <| (congrArg Inv.inv ih).trans (map_inv σ _).symm
  let _ : Finite (K →* T) := Finite.of_injective _ inj
  have homs : Nat.card (K →* T) ≤ m.factorial ^ 3 := by
    have h := Nat.card_le_card_of_injective _ inj
    simpa [T,Nat.card_prod,Fintype.card_perm,pow_succ,Nat.mul_assoc] using h
  let ev (g : K) (ρ : K →* T) := ρ g
  have sep : Function.Injective ev := by
    intro g h hgh
    apply Subtype.ext
    ext x
    let O := MulAction.orbit K x
    let _ : Finite O := Finite.of_surjective (fun g : K => (⟨g • x, MulAction.mem_orbit _ _⟩ : O))
      (by rintro ⟨y,g,hy⟩; exact ⟨g,Subtype.ext hy⟩)
    let _ := Fintype.ofFinite O
    have cardO : Fintype.card O ≤ m := by simpa only [←Nat.card_eq_fintype_card] using horb x
    let emb : O ↪ Fin m := (Fintype.equivFin O).toEmbedding.trans (Fin.castLEEmb cardO)
    let ρ := (Equiv.Perm.viaEmbeddingHom emb).comp (MulAction.toPermHom K O)
    have eqr := Equiv.Perm.viaEmbeddingHom_injective emb (congrFun hgh ρ)
    have ee := congrArg (fun f : Equiv.Perm O => (f ⟨x,MulAction.mem_orbit_self x⟩ : ℤ)) eqr
    exact ee
  have bound := Nat.card_le_card_of_injective _ sep
  change Nat.card K ≤ _
  exact bound.trans <| by
    rw [Nat.card_fun]
    simp only [T,Nat.card_perm,Nat.card_fin]
    exact Nat.pow_le_pow_right (Nat.factorial_pos _) homs


open OMA.S_mo_113783

private def CommonBase (S : Set (Equiv.Perm ℤ)) : Prop :=
  ∃ d base : ℤ, 0 < d ∧ 1 < base ∧ ∀ f ∈ S,
    ∃ x y : ℤ, ∃ u v : ℕ,
      (∀ k l : ℤ, x + d * base ^ u * k ≠ y + d * base ^ v * l) ∧
      (∀ k : ℤ, f (x + d * base ^ u * k) = y + d * base ^ v * k) ∧
      (∀ k : ℤ, f (y + d * base ^ v * k) = x + d * base ^ u * k) ∧
      ∀ z : ℤ, (¬ ∃ k : ℤ, z = x + d * base ^ u * k) →
        (¬ ∃ k : ℤ, z = y + d * base ^ v * k) → f z = z

/-- All integer orbits are at most eight when every modulus is a power of one base
times a common factor. The exponents and the base are unrestricted. -/
def H1 : Prop := ∀ a b c : Equiv.Perm ℤ,
  let S := ({a, b, c} : Set (Equiv.Perm ℤ))
  let K := Subgroup.closure S
  Finite K → CommonBase S → ∀ x : ℤ, Nat.card (MulAction.orbit K x) ≤ 8

/-- The remaining orbit bound for triples with arbitrary moduli,
excluding the aligned case above. -/
def H2 : Prop := ∃ n : ℕ, ∀ a b c : Equiv.Perm ℤ,
  IsClassTransposition a → IsClassTransposition b → IsClassTransposition c →
  a ≠ b → a ≠ c → b ≠ c →
  let S := ({a, b, c} : Set (Equiv.Perm ℤ))
  let K := Subgroup.closure S
  Finite K → ¬ CommonBase S → ∀ x : ℤ, Nat.card (MulAction.orbit K x) ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_mo_113783.main := by
  intro aligned
  rintro ⟨n, residual⟩
  let m := max 8 n
  refine ⟨m.factorial ^ (m.factorial ^ 3), ?_⟩
  intro a b c ha hb hc hab hac hbc hf
  let S := ({a, b, c} : Set (Equiv.Perm ℤ))
  let K := Subgroup.closure S
  letI : Finite K := hf
  apply orbit_bound a b c m K rfl
  intro x
  by_cases h : CommonBase S
  · exact (aligned a b c hf h x).trans (le_max_left _ _)
  · exact (residual a b c ha hb hc hab hac hbc hf h x).trans (le_max_right _ _)

end OMA.R_mo_113783_R2
