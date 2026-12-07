import OMAStatements.S_mo_31174

private lemma not_countable_assoc {α : Type} (z : α) (g : ℕ → α)
    (hg_inj : Function.Injective g) (hg_ne : ∀ n, g n ≠ z) :
    ¬ Set.Countable {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := by
  classical
  let φ : Set ℕ → (α → α → α) := fun S a _ => if a ∈ g '' S then a else z
  have hφ_mem : ∀ S : Set ℕ, φ S ∈ {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := by
    intro S a b c
    by_cases ha : a ∈ g '' S
    · simp only [φ, if_pos ha]
    · have hz : z ∉ g '' S := by
        rintro ⟨n, _, hn⟩
        exact hg_ne n hn
      simp only [φ, if_neg ha, if_neg hz]
  have hφ_inj : Function.Injective φ := by
    intro S T hST
    ext n
    have hval : φ S (g n) z = φ T (g n) z := congrFun (congrFun hST (g n)) z
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T
    · simp [hS, hT]
    · have h1 : g n ∈ g '' S := ⟨n, hS, rfl⟩
      have h2 : g n ∉ g '' T := by rintro ⟨m, hm, hmn⟩; exact hT (hg_inj hmn ▸ hm)
      simp only [φ, if_pos h1, if_neg h2] at hval
      exact absurd hval (hg_ne n)
    · have h1 : g n ∉ g '' S := by rintro ⟨m, hm, hmn⟩; exact hS (hg_inj hmn ▸ hm)
      have h2 : g n ∈ g '' T := ⟨n, hT, rfl⟩
      simp only [φ, if_neg h1, if_pos h2] at hval
      exact absurd hval.symm (hg_ne n)
    · simp [hS, hT]
  intro hcount
  have : Countable {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := hcount.to_subtype
  let ψ : Set ℕ → {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} :=
    fun S => ⟨φ S, hφ_mem S⟩
  have hψ_inj : Function.Injective ψ := fun S T h => hφ_inj (congrArg Subtype.val h)
  have : Countable (Set ℕ) := hψ_inj.countable
  have hle : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hlt : Cardinal.aleph0 < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, ← Cardinal.mk_nat]
    exact Cardinal.cantor (Cardinal.mk ℕ)
  exact not_lt_of_ge hle hlt

theorem OMA.solution : type_of% @OMA.S_mo_31174.main := by
  constructor
  · exact not_countable_assoc (0 : ℕ) (fun n => n + 1) (fun _ _ h => Nat.succ.inj h)
      (fun n => Nat.succ_ne_zero n)
  · exact not_countable_assoc (1 : ℕ+) (fun n => ⟨n + 2, Nat.succ_pos _⟩)
      (fun x y h => by
        have h1 : x + 2 = y + 2 := congrArg PNat.val h
        omega)
      (fun n h => by
        have h1 : n + 2 = 1 := congrArg PNat.val h
        omega)
