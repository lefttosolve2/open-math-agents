import OMAStatements.S_mo_506166
open OMA.S_mo_506166
universe u
namespace OMAAux_S_mo_506166
abbrev A506 := ℤ × ℤ × ℕ × ℕ
def S506 : AddSubmonoid A506 where
  carrier := {m | (m.2.2.1 + m.2.2.2 = 0 → 0 ≤ m.1 ∧ 0 ≤ m.2.1) ∧
    (m.2.2.1 + m.2.2.2 = 1 → 0 ≤ m.1 ∨ 1 ≤ m.2.1)}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ ⟨h0, h1⟩ ⟨h0', h1'⟩
    simp only [Set.mem_setOf_eq, Prod.mk_add_mk] at h0 h1 h0' h1' ⊢
    omega
theorem mem506 (a b : ℤ) (c d : ℕ) : (a, b, c, d) ∈ S506 ↔
    (c + d = 0 → 0 ≤ a ∧ 0 ≤ b) ∧ (c + d = 1 → 0 ≤ a ∨ 1 ≤ b) := Iff.rfl
def al : S506 := ⟨(1,0,0,0), by rw [mem506]; omega⟩
def be : S506 := ⟨(0,1,0,0), by rw [mem506]; omega⟩
def ga : S506 := ⟨(0,0,1,0), by rw [mem506]; omega⟩
def de : S506 := ⟨(0,0,0,1), by rw [mem506]; omega⟩
def s1 : S506 := ⟨(-1,1,1,0), by rw [mem506]; omega⟩
def s2 : S506 := ⟨(-1,1,0,1), by rw [mem506]; omega⟩
theorem div506 (m : S506) (hm : m ≠ 0) : (∃ n : S506, m = al + n) ∨ (∃ n : S506, m = be + n) := by
  obtain ⟨⟨a, b, c, d⟩, h⟩ := m
  have h' := (mem506 a b c d).1 h
  have hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hm rfl
  by_cases h1 : (a - 1, b, c, d) ∈ S506
  · left
    refine ⟨⟨_, h1⟩, Subtype.ext ?_⟩
    show (a, b, c, d) = ((1,0,0,0) : A506) + (a - 1, b, c, d)
    simp
  · right
    have h2 : (a, b - 1, c, d) ∈ S506 := by
      rw [mem506] at h1 ⊢
      omega
    refine ⟨⟨_, h2⟩, Subtype.ext ?_⟩
    show (a, b, c, d) = ((0,1,0,0) : A506) + (a, b - 1, c, d)
    simp
abbrev R506.{v} := AddMonoidAlgebra (ULift.{v} (ZMod 2)) S506
theorem aux506.{v} (R : Type v) [CommRing R] (I J : Ideal R)
    (h : Cardinal.mk (↥(I ⊓ J : Ideal R) ⧸ (Submodule.comap (I ⊓ J : Ideal R).subtype (I * J)))
      ≤ Cardinal.mk (R ⧸ (I ⊔ J)))
    (x : Fin 3 → R) (hx : ∀ i, x i ∈ I ⊓ J) (hne : ∀ i j : Fin 3, i < j → x i - x j ∉ I * J)
    (h2 : ∀ f : R, f ∈ I ⊔ J ∨ f - 1 ∈ I ⊔ J) : False := by
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 h
  let w : Fin 3 → (↥(I ⊓ J : Ideal R) ⧸ (Submodule.comap (I ⊓ J : Ideal R).subtype (I * J))) :=
    fun i => Submodule.Quotient.mk ⟨x i, hx i⟩
  have hw : Function.Injective w := by
    have key : ∀ i j : Fin 3, i < j → w i ≠ w j := by
      intro i j hij heq
      apply hne i j hij
      have := (Submodule.Quotient.eq _).1 heq
      simpa using this
    intro i j hij
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd hij (key i j h')
    · exact h'
    · exact absurd hij.symm (key j i h')
  let q : Fin 2 → R ⧸ (I ⊔ J) := ![0, 1]
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rcases h2 f with h' | h'
    · exact ⟨0, (Ideal.Quotient.eq_zero_iff_mem.2 h').symm⟩
    · refine ⟨1, ?_⟩
      have := (Ideal.Quotient.mk_eq_mk_iff_sub_mem f 1).2 h'
      rw [this, map_one]
      rfl
  have hinj : Function.Injective (fun i => Function.surjInv hq (emb (w i))) :=
    (Function.injective_surjInv hq).comp (emb.injective.comp hw)
  have := Fintype.card_le_of_injective _ hinj
  simp at this
theorem main_aux : ¬ (∀ (R : Type u) [CommRing R] [IsDomain R] (a b : R), a ≠ 0 → b ≠ 0 →
      let I : Ideal R := Ideal.span {a}
      let J : Ideal R := Ideal.span {b}
      let K : Submodule R ↥(I ⊓ J : Ideal R) :=
        Submodule.comap (I ⊓ J : Ideal R).subtype (I * J)
      Cardinal.mk (↥(I ⊓ J : Ideal R) ⧸ K) ≤ Cardinal.mk (R ⧸ (I ⊔ J))) := by
  intro H
  let k := ULift.{u} (ZMod 2)
  haveI : NoZeroDivisors k :=
    Function.Injective.noZeroDivisors (ULift.ringEquiv : k ≃+* ZMod 2) (ULift.ringEquiv).injective
      (map_zero _) (map_mul _)
  haveI : Nontrivial k := (ULift.ringEquiv : k ≃+* ZMod 2).toEquiv.nontrivial
  haveI : NoZeroDivisors R506.{u} := by
    let f : R506.{u} →+* AddMonoidAlgebra k A506 := AddMonoidAlgebra.mapDomainRingHom k S506.subtype
    have hf : Function.Injective f := AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
    exact Function.Injective.noZeroDivisors f hf (map_zero _) (map_mul _)
  haveI : IsDomain R506.{u} := NoZeroDivisors.to_isDomain _
  let X : S506 → R506.{u} := fun m => AddMonoidAlgebra.single m 1
  have hX : ∀ m n, X (m + n) = X m * X n := by
    intro m n
    show _ = _
    simp only [X]
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  have hX0 : ∀ m, X m ≠ 0 := by
    intro m h
    have := congrArg (fun f : R506.{u} => f.coeff m) h
    simp [X] at this
  have h := H R506.{u} (X al) (X be) (hX0 _) (hX0 _)
  simp only at h
  set I : Ideal R506.{u} := Ideal.span {X al} with hI
  set J : Ideal R506.{u} := Ideal.span {X be} with hJ
  have m1 : al + s1 = be + ga := by
    apply Subtype.ext
    show ((1,0,0,0) : A506) + (-1,1,1,0) = (0,1,0,0) + (0,0,1,0)
    simp
  have m2 : al + s2 = be + de := by
    apply Subtype.ext
    show ((1,0,0,0) : A506) + (-1,1,0,1) = (0,1,0,0) + (0,0,0,1)
    simp
  have hx : ∀ s g : S506, al + s = be + g → X (be + g) ∈ I ⊓ J := by
    intro s g hsg
    refine ⟨?_, ?_⟩
    · rw [← hsg, hX]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [hX]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hIJ : I * J = Ideal.span {X al * X be} := Ideal.span_singleton_mul_span_singleton _ _
  have hno : ∀ (y : R506.{u}) (m : S506), y ∈ I * J → y.coeff m ≠ 0 → ∃ n : S506, m = al + be + n := by
    intro y m hy hm
    rw [hIJ, Ideal.mem_span_singleton', ] at hy
    obtain ⟨z, hz⟩ := hy
    by_contra hc
    apply hm
    rw [← hz, ← hX]
    exact AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne _ _ (fun d hd => hc ⟨d, by rw [← hd, add_comm]⟩)
  have n1 : ∀ n : S506, be + ga ≠ al + be + n := by
    intro n hn
    have hn' := congrArg Subtype.val hn
    obtain ⟨⟨a, b, c, d⟩, hm⟩ := n
    change ((0,1,0,0) : A506) + (0,0,1,0) = (1,0,0,0) + (0,1,0,0) + (a,b,c,d) at hn'
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hn'
    rw [mem506] at hm
    omega
  have n2 : ∀ n : S506, be + de ≠ al + be + n := by
    intro n hn
    have hn' := congrArg Subtype.val hn
    obtain ⟨⟨a, b, c, d⟩, hm⟩ := n
    change ((0,1,0,0) : A506) + (0,0,0,1) = (1,0,0,0) + (0,1,0,0) + (a,b,c,d) at hn'
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hn'
    rw [mem506] at hm
    omega
  have n12 : be + ga ≠ be + de := by
    intro hn
    have hn' := congrArg Subtype.val hn
    change ((0,1,0,0) : A506) + (0,0,1,0) = (0,1,0,0) + (0,0,0,1) at hn'
    simp at hn'
  have hsup : ∀ m : S506, m ≠ 0 → ∀ c : k, AddMonoidAlgebra.single m c ∈ I ⊔ J := by
    intro m hm c
    have e : ∀ a n : S506, m = a + n → (AddMonoidAlgebra.single m c : R506.{u}) = X a * AddMonoidAlgebra.single n c := by
      intro a n h
      simp [X, AddMonoidAlgebra.single_mul_single, h]
    rcases div506 m hm with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [e al n hn]
      exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · rw [e be n hn]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hdec : ∀ f : R506.{u}, ∃ c : k, f - AddMonoidAlgebra.single 0 c ∈ I ⊔ J := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add f g hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      refine ⟨a + b, ?_⟩
      have := add_mem ha hb
      rw [AddMonoidAlgebra.single_add]
      convert this using 1
      abel
    | single m c =>
      by_cases hm : m = 0
      · subst hm
        exact ⟨c, by simp⟩
      · exact ⟨0, by simpa using hsup m hm c⟩
  refine aux506 R506.{u} I J h ![0, X (be + ga), X (be + de)] ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact zero_mem _
    · exact hx s1 ga m1
    · exact hx s2 de m2
  · intro i j hij hmem
    fin_cases i <;> fin_cases j <;> simp at hij
    · have hmem' : X (be + ga) ∈ I * J := by simpa using neg_mem hmem
      obtain ⟨n, hn⟩ := hno _ (be + ga) hmem' (by simp [X])
      exact n1 n hn
    · have hmem' : X (be + de) ∈ I * J := by simpa using neg_mem hmem
      obtain ⟨n, hn⟩ := hno _ (be + de) hmem' (by simp [X])
      exact n2 n hn
    · have hmem' : X (be + ga) - X (be + de) ∈ I * J := by simpa using hmem
      obtain ⟨n, hn⟩ := hno _ (be + ga) hmem' (by
        simp only [X, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne n12, sub_zero]
        exact one_ne_zero)
      exact n1 n hn
  · intro f
    obtain ⟨c, hc⟩ := hdec f
    have hc2 : c = 0 ∨ c = 1 := by
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases this c.down with h' | h'
      · left; exact ULift.ext _ _ h'
      · right; exact ULift.ext _ _ h'
    rcases hc2 with h' | h'
    · left
      rw [h', AddMonoidAlgebra.single_zero, sub_zero] at hc
      exact hc
    · right
      rw [h', ← AddMonoidAlgebra.one_def] at hc
      exact hc
end OMAAux_S_mo_506166

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := by exact @OMAAux_S_mo_506166.main_aux
