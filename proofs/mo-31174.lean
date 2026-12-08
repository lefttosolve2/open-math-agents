import OMAStatements.S_mo_31174

namespace Mo31174Proof

/-- Injectively embed `ℕ → Bool` into the set of associative binary operations on `ℕ`:
every output lies in `{0, 1}`, and whenever either argument is `≤ 1` the output is `0`. -/
private def embedNat (g : ℕ → Bool) : ℕ → ℕ → ℕ :=
  fun a b => if 2 ≤ a ∧ 2 ≤ b then (if g (a - 2) then 1 else 0) else 0

private lemma embedNat_le_one (g : ℕ → Bool) (a b : ℕ) : embedNat g a b ≤ 1 := by
  unfold embedNat
  split_ifs <;> omega

private lemma embedNat_eq_zero_of_lt_left (g : ℕ → Bool) {a b : ℕ} (ha : ¬ 2 ≤ a) :
    embedNat g a b = 0 := by
  unfold embedNat
  simp [ha]

private lemma embedNat_eq_zero_of_lt_right (g : ℕ → Bool) {a b : ℕ} (hb : ¬ 2 ≤ b) :
    embedNat g a b = 0 := by
  unfold embedNat
  simp [hb]

private lemma embedNat_assoc (g : ℕ → Bool) (a b c : ℕ) :
    embedNat g (embedNat g a b) c = embedNat g a (embedNat g b c) := by
  have h1 : ¬ (2 ≤ embedNat g a b) := by have := embedNat_le_one g a b; omega
  have h2 : ¬ (2 ≤ embedNat g b c) := by have := embedNat_le_one g b c; omega
  rw [embedNat_eq_zero_of_lt_left g h1, embedNat_eq_zero_of_lt_right g h2]

private lemma embedNat_injective : Function.Injective embedNat := by
  intro g₁ g₂ h
  funext n
  have hn := congr_fun (congr_fun h (n + 2)) 2
  dsimp only [embedNat] at hn
  have hcond : 2 ≤ n + 2 ∧ 2 ≤ 2 := ⟨by omega, le_rfl⟩
  simp only [hcond, and_self, ite_true, Nat.add_sub_cancel] at hn
  cases hg1 : g₁ n <;> cases hg2 : g₂ n <;> simp [hg1, hg2] at hn ⊢

/-- Injectively embed `ℕ → Bool` into the set of associative binary operations on `ℕ+`:
every output lies in `{1, 2}`, and whenever either argument is `≤ 2` the output is `1`. -/
private def embedPNat (g : ℕ → Bool) : ℕ+ → ℕ+ → ℕ+ :=
  fun a b => if 3 ≤ (a : ℕ) ∧ 3 ≤ (b : ℕ) then (if g ((a : ℕ) - 3) then (2 : ℕ+) else (1 : ℕ+))
    else (1 : ℕ+)

private lemma embedPNat_le_two (g : ℕ → Bool) (a b : ℕ+) : (embedPNat g a b : ℕ) ≤ 2 := by
  unfold embedPNat
  split_ifs <;> decide

private lemma embedPNat_eq_one_of_lt_left (g : ℕ → Bool) {a b : ℕ+} (ha : ¬ 3 ≤ (a : ℕ)) :
    embedPNat g a b = (1 : ℕ+) := by
  unfold embedPNat
  simp [ha]

private lemma embedPNat_eq_one_of_lt_right (g : ℕ → Bool) {a b : ℕ+} (hb : ¬ 3 ≤ (b : ℕ)) :
    embedPNat g a b = (1 : ℕ+) := by
  unfold embedPNat
  simp [hb]

private lemma embedPNat_assoc (g : ℕ → Bool) (a b c : ℕ+) :
    embedPNat g (embedPNat g a b) c = embedPNat g a (embedPNat g b c) := by
  have h1 : ¬ (3 ≤ (embedPNat g a b : ℕ)) := by have := embedPNat_le_two g a b; omega
  have h2 : ¬ (3 ≤ (embedPNat g b c : ℕ)) := by have := embedPNat_le_two g b c; omega
  rw [embedPNat_eq_one_of_lt_left g h1, embedPNat_eq_one_of_lt_right g h2]

private lemma embedPNat_injective : Function.Injective embedPNat := by
  intro g₁ g₂ h
  funext n
  let a : ℕ+ := ⟨n + 3, by omega⟩
  let b : ℕ+ := ⟨3, by omega⟩
  have hn := congr_fun (congr_fun h a) b
  dsimp only [embedPNat, a, b] at hn
  have hcond : 3 ≤ n + 3 ∧ 3 ≤ 3 := ⟨by omega, le_rfl⟩
  simp only [PNat.mk_coe, hcond, and_self, ite_true, Nat.add_sub_cancel] at hn
  cases hg1 : g₁ n <;> cases hg2 : g₂ n <;> simp [hg1, hg2] at hn ⊢

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro _
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have hnn := congr_fun hn n
  cases hfnn : f n n <;> simp [hfnn] at hnn

private lemma main_proof :
    ¬ Set.Countable {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)} ∧
    ¬ Set.Countable {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)} := by
  constructor
  · intro hc
    have hsub : Countable {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)} :=
      Set.Countable.to_subtype hc
    have hinj : Function.Injective
        (fun g : ℕ → Bool => (⟨embedNat g, embedNat_assoc g⟩ :
          {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)})) :=
      fun _ _ h => embedNat_injective (congr_arg Subtype.val h)
    exact not_countable_nat_to_bool (Function.Injective.countable hinj)
  · intro hc
    have hsub : Countable {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)} :=
      Set.Countable.to_subtype hc
    have hinj : Function.Injective
        (fun g : ℕ → Bool => (⟨embedPNat g, embedPNat_assoc g⟩ :
          {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)})) :=
      fun _ _ h => embedPNat_injective (congr_arg Subtype.val h)
    exact not_countable_nat_to_bool (Function.Injective.countable hinj)

end Mo31174Proof

theorem OMA.solution : type_of% @OMA.S_mo_31174.main :=
  Mo31174Proof.main_proof
