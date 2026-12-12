import OMAStatements.S_mo_212111
import Mathlib

open OMA.S_mo_212111 in
/-- The pullback is the equalizer subring; base change spans are built from lists; connective
triples vanish by upward induction (surjective `α₁` plus Mayer–Vietoris bijectivity kills `G₂`,
then `G'`, then `G₁`); a non-connective example is `ℤ, ℤ, ℤ × ℤ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_212111.main := by
  have P3 : ∀ (T : CofiberHomotopyTriple.{_}), IsConnective T → ∀ k : ℤ,
      Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
    intro T ⟨n₀, hn₀⟩ k
    have step : ∀ n, (∀ j < n, Subsingleton (T.G₁ j) ∧ Subsingleton (T.G₂ j) ∧
        Subsingleton (T.G' j)) →
        Subsingleton (T.G₁ n) ∧ Subsingleton (T.G₂ n) ∧ Subsingleton (T.G' n) := by
      intro n hlow
      let := T.inst₁ n
      let := T.inst₂ n
      let := T.inst' n
      have hsurj := T.bottom_surj₁ n hlow
      have hbij := T.mv_bij n
      have key : ∀ b : T.G₂ n, b = 0 := by
        intro b
        obtain ⟨a', ha'⟩ := hsurj (T.α₁ n 0 - T.α₂ n b)
        have := hbij.1 (a₁ := ((0 : T.G₁ n), b)) (a₂ := (a', 0))
          (by show T.α₁ n 0 - T.α₂ n b = T.α₁ n a' - T.α₂ n 0; rw [ha', map_zero (T.α₂ n), sub_zero])
        exact congrArg Prod.snd this
      have h2 : Subsingleton (T.G₂ n) := ⟨fun b b' => by rw [key b, key b']⟩
      have h' : Subsingleton (T.G' n) := T.bottom_zero₂ n hlow h2
      have h1 : Subsingleton (T.G₁ n) := by
        constructor
        intro a a'
        have := hbij.1 (a₁ := (a, (0 : T.G₂ n))) (a₂ := (a', 0)) (Subsingleton.elim _ _)
        exact congrArg Prod.fst this
      exact ⟨h1, h2, h'⟩
    have all : ∀ n, n₀ ≤ n → ∀ j < n, Subsingleton (T.G₁ j) ∧ Subsingleton (T.G₂ j) ∧
        Subsingleton (T.G' j) := by
      intro n hn
      induction n, hn using Int.le_induction with
      | base => exact hn₀
      | succ n hn ih =>
        intro j hj
        rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hj) with h | h
        · exact ih j h
        · subst h
          exact step j ih
    exact all (max (k + 1) n₀) (le_max_right _ _) k
      (lt_of_lt_of_le (Int.lt_add_one_iff.mpr le_rfl) (le_max_left _ _))
  refine ⟨?_, ⟨?_, ?_⟩, P3, ?_, ?_⟩
  · intro R₁ R₂ R' _ _ _ f₁ f₂ hf₁
    let S : Subring (R₁ × R₂) :=
      RingHom.eqLocus (f₁.comp (RingHom.fst R₁ R₂)) (f₂.comp (RingHom.snd R₁ R₂))
    let inst : CommRing (MilnorPullback f₁ f₂) := (inferInstance : CommRing S)
    refine ⟨inst, (RingHom.fst R₁ R₂).comp S.subtype, (RingHom.snd R₁ R₂).comp S.subtype,
      ?_, ?_, ?_, ?_⟩
    · intro x
      exact x.2
    · intro b
      obtain ⟨a, ha⟩ := hf₁ (f₂ b)
      exact ⟨⟨(a, b), ha⟩, rfl⟩
    · intro a b h
      refine ⟨⟨(a, b), h⟩, ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨⟨a', b'⟩, h'⟩ ⟨h1, h2⟩
      change a' = a at h1
      change b' = b at h2
      subst h1 h2
      rfl
    · intro r'
      obtain ⟨a, ha⟩ := hf₁ r'
      exact ⟨a, 0, by simp [ha]⟩
  · intro R R' _ _ f M _ _ M' _ _ B hf m'
    obtain ⟨l, rfl⟩ := B.span m'
    induction l with
    | nil => exact ⟨0, B.map_zero⟩
    | cons p l ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨r, hr⟩ := hf p.1
      refine ⟨r • p.2 + m, ?_⟩
      rw [B.map_add, B.map_smul, hr, hm]
      simp only [List.map_cons, List.foldr_cons]
  · intro R R' _ _ f M _ _ M' _ _ B hM
    have key : ∀ m' : M', m' = 0 := by
      intro m'
      obtain ⟨l, rfl⟩ := B.span m'
      induction l with
      | nil => rfl
      | cons p l ih =>
        simp only [List.map_cons, List.foldr_cons]
        rw [ih, Subsingleton.elim p.2 0, B.map_zero, smul_zero, add_zero]
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  · intro C D F R hM
    exact ⟨CatEquivalence.mk hM.η hM.η_iso hM.η_nat hM.ε
      (fun Y => hM.ε_iso_of_cofiber_zero Y (fun k => P3 (hM.cofiber Y) (hM.cofiber_conn Y) k))
      hM.ε_nat⟩
  · have nZ : ¬ Subsingleton ℤ := fun h => absurd (@Subsingleton.elim ℤ h 0 1) (by norm_num)
    have nZZ : ¬ Subsingleton (ℤ × ℤ) := fun h =>
      absurd (@Subsingleton.elim (ℤ × ℤ) h (0, 0) (1, 0)) (by simp)
    refine ⟨CofiberHomotopyTriple.mk (fun _ => ℤ) (fun _ => ℤ) (fun _ => ℤ × ℤ)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => AddMonoidHom.inl ℤ ℤ) (fun _ => -(AddMonoidHom.inr ℤ ℤ)) (fun _ => ?_)
      (fun n h => absurd (h (n - 1) (by omega)).1 nZ)
      (fun n h _ => absurd (h (n - 1) (by omega)).1 nZ), ?_⟩
    · refine ⟨fun p q h => ?_, fun z => ⟨(z.1, z.2), ?_⟩⟩
      · simp only [AddMonoidHom.neg_apply, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply,
          sub_neg_eq_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2
      · simp
    · intro k
      exact ⟨nZ, nZ, nZZ⟩
