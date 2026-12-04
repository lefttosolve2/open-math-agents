import OMAStatements.S_mo_499093

namespace OMA.P499093

open OMA.S_mo_499093

universe u

private theorem zero_add {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    M.add M.zero a = a := by
  simpa [Term.eval] using h (.add .zero x, x) (by simp [equations]) ![a, a, a]

private theorem add_zero {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    M.add a M.zero = a := by
  simpa [Term.eval] using h (.add x .zero, x) (by simp [equations]) ![a, a, a]

private theorem add_assoc {A : Type u} {M : Algebra A} (h : Models M) (a b c : A) :
    M.add (M.add a b) c = M.add a (M.add b c) := by
  simpa [Term.eval] using
    h (.add (.add x y) z, .add x (.add y z)) (by simp [equations]) ![a, b, c]

private theorem sup_comm {A : Type u} {M : Algebra A} (h : Models M) (a b : A) :
    M.sup a b = M.sup b a := by
  simpa [Term.eval] using h (.sup x y, .sup y x) (by simp [equations]) ![a, b, b]

private theorem sup_add {A : Type u} {M : Algebra A} (h : Models M) (a b : A) :
    M.sup a (M.add a b) = M.add a b := by
  simpa [Term.eval] using
    h (.sup x (.add x y), .add x y) (by simp [equations]) ![a, b, b]

private theorem power_one {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    power M a 1 = a :=
  zero_add h a

private theorem power_add {A : Type u} {M : Algebra A} (h : Models M)
    (a : A) (m n : ℕ) :
    power M a (m + n) = M.add (power M a m) (power M a n) := by
  induction n with
  | zero =>
      change power M a m = M.add (power M a m) M.zero
      exact (add_zero h _).symm
  | succ n ih =>
      change M.add (power M a (m + n)) a = M.add (power M a m) (M.add (power M a n) a)
      rw [ih, add_assoc h]

private theorem power_sup_of_le {A : Type u} {M : Algebra A} (h : Models M)
    (a : A) {m n : ℕ} (hle : m ≤ n) :
    M.sup (power M a m) (power M a n) = power M a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [power_add h]
  exact sup_add h _ _

private def generated {A : Type u} {M : Algebra A} (h : Models M)
    (a : A) : Subalgebras M := by
  refine ⟨Set.range (power M a), ⟨⟨0, rfl⟩, ?_, ?_⟩⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨m + n, power_add h a m n⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with hmn | hnm
    · exact ⟨n, (power_sup_of_le h a hmn).symm⟩
    · exact ⟨m, ((sup_comm h _ _).trans (power_sup_of_le h a hnm)).symm⟩

private theorem mem_generated {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    a ∈ (generated h a).val :=
  ⟨1, power_one h a⟩

private theorem generated_least {A : Type u} {M : Algebra A} (h : Models M)
    (a : A) (S : Subalgebras M) (ha : a ∈ S.val) :
    (generated h a).val ⊆ S.val := by
  rintro _ ⟨n, rfl⟩
  rcases S.property with ⟨hzero, hadd, _⟩
  induction n with
  | zero => exact hzero
  | succ n ih => exact hadd _ ih a ha

private theorem sup_of_mem_generated {A : Type u} {M : Algebra A} (h : Models M)
    {a b : A} (hb : b ∈ (generated h a).val) (hne : b ≠ M.zero) :
    M.sup a b = b := by
  obtain ⟨n, rfl⟩ := hb
  cases n with
  | zero => exact (hne rfl).elim
  | succ n =>
      have hle : 1 ≤ n + 1 := by omega
      simpa only [power_one h] using (power_sup_of_le h a hle)

private theorem generated_injective {A : Type u} {M : Algebra A} (h : Models M) :
    Function.Injective (generated h) := by
  intro a b hab
  have ha : a ∈ (generated h b).val := by
    rw [← hab]
    exact mem_generated h a
  have hb : b ∈ (generated h a).val := by
    rw [hab]
    exact mem_generated h b
  have only_zero {c : A} (hc : c ∈ (generated h M.zero).val) : c = M.zero := by
    obtain ⟨n, rfl⟩ := hc
    induction n with
    | zero => rfl
    | succ n ih =>
        change M.add (power M M.zero n) M.zero = M.zero
        rw [add_zero h, ih]
  by_cases heqa : a = M.zero
  · subst a
    exact (only_zero hb).symm
  by_cases heqb : b = M.zero
  · subst b
    exact only_zero ha
  calc
    a = M.sup b a := (sup_of_mem_generated h ha heqa).symm
    _ = M.sup a b := sup_comm h b a
    _ = b := sup_of_mem_generated h hb heqb

private def naturals : Algebra ℕ :=
  ⟨0, Nat.add, max⟩

private theorem naturals_models : Models naturals := by
  intro e he v
  simp only [equations, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he <;> subst e
  all_goals simp only [Term.eval, naturals]
  · exact Nat.zero_add _
  · exact Nat.add_zero _
  · exact Nat.add_assoc _ _ _
  · exact max_self _
  · exact max_comm _ _
  · exact max_assoc _ _ _
  · exact max_eq_right (Nat.le_add_right _ _)

private theorem naturals_power (n : ℕ) : power naturals 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change power naturals 1 n + 1 = n + 1
      rw [ih]

theorem main :
    (∀ (A : Type u) (M : Algebra A), Models M →
      (∀ a b c, M.add (M.add a b) c = M.add a (M.add b c)) ∧ NoGap M) ∧
    ∃ (M : Algebra ℕ) (a : ℕ), Models M ∧
      Function.Injective (power M a) ∧ (Set.range (power M a)).Infinite := by
  constructor
  · intro A M h
    refine ⟨add_assoc h, ?_, ?_⟩
    · exact ⟨generated h, generated_injective h,
        fun a => ⟨mem_generated h a, generated_least h a⟩⟩
    · rintro ⟨enumerate, hinj⟩
      exact ⟨enumerate ∘ generated h, hinj.comp (generated_injective h)⟩
  · have hinj : Function.Injective (power naturals 1) := by
      intro a b hab
      simpa only [naturals_power] using hab
    exact ⟨naturals, 1, naturals_models, hinj, Set.infinite_range_of_injective hinj⟩

end OMA.P499093

theorem OMA.solution : type_of% @OMA.S_mo_499093.main := OMA.P499093.main
