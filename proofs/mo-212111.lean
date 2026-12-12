import OMAStatements.S_mo_212111
import Mathlib

/-!
1. The Milnor pullback is the equalizer subring of `f₁ ∘ fst` and `f₂ ∘ snd`.
2. Spanning sums are rewritten inside `B` (surjective case) or vanish (trivial `M`).
3. Upward induction from the connectivity bound: if all lower degrees vanish then
   `α₁` is onto, so injectivity of `α₁ - α₂` kills `G₂`, then `G'` vanishes, then `G₁`.
4. The counit is an isomorphism by 3.
5. `G₁ = G₂ = ZMod 2`, `G' = ZMod 2 × ZMod 2` with `inl`, `inr`; the bottom axioms are vacuous.
-/

open OMA.S_mo_212111 in
theorem OMA.solution : type_of% @OMA.S_mo_212111.main := by
  have P3 : ∀ (T : CofiberHomotopyTriple), IsConnective T →
      ∀ k : ℤ, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
    intro T ⟨n₀, hn₀⟩
    have step : ∀ n : ℤ,
        (∀ k < n, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k)) →
        Subsingleton (T.G₁ n) ∧ Subsingleton (T.G₂ n) ∧ Subsingleton (T.G' n) := by
      intro n h
      let _ : AddCommGroup (T.G₁ n) := T.inst₁ n
      let _ : AddCommGroup (T.G₂ n) := T.inst₂ n
      let _ : AddCommGroup (T.G' n) := T.inst' n
      have hs := T.bottom_surj₁ n h
      have hb := T.mv_bij n
      have h2 : Subsingleton (T.G₂ n) := by
        have key : ∀ g : T.G₂ n, g = 0 := by
          intro g
          obtain ⟨g1, hg1⟩ := hs (T.α₂ n g)
          have e : (g1, g) = ((0, 0) : T.G₁ n × T.G₂ n) := hb.1 (by simp [hg1])
          exact (Prod.ext_iff.mp e).2
        exact ⟨fun x y => by rw [key x, key y]⟩
      have h3 : Subsingleton (T.G' n) := T.bottom_zero₂ n h h2
      have h1 : Subsingleton (T.G₁ n) := by
        have key : ∀ g : T.G₁ n, g = 0 := by
          intro g
          have e : (g, (0 : T.G₂ n)) = ((0, 0) : T.G₁ n × T.G₂ n) :=
            hb.1 (@Subsingleton.elim _ h3 _ _)
          exact (Prod.ext_iff.mp e).1
        exact ⟨fun x y => by rw [key x, key y]⟩
      exact ⟨h1, h2, h3⟩
    have all : ∀ j : ℕ, ∀ k < n₀ + j,
        Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
      intro j
      induction j with
      | zero =>
        intro k hk
        exact hn₀ k (by omega)
      | succ j ih =>
        intro k hk
        rcases lt_or_ge k (n₀ + j) with h | h
        · exact ih k h
        · have hk' : k = n₀ + j := by omega
          subst hk'
          exact step _ ih
    intro k
    exact all ((k - n₀ + 1).toNat) k (by omega)
  refine ⟨?_, ⟨?_, ?_⟩, P3, ?_, ?_⟩
  · intro R₁ R₂ R' _ _ _ f₁ f₂ hf
    let S : Subring (R₁ × R₂) :=
      (f₁.comp (RingHom.fst R₁ R₂)).eqLocus (f₂.comp (RingHom.snd R₁ R₂))
    refine ⟨(inferInstance : CommRing S), (RingHom.fst R₁ R₂).comp S.subtype,
      (RingHom.snd R₁ R₂).comp S.subtype, ?_, ?_, ?_, ?_⟩
    · intro x
      exact x.2
    · intro b
      obtain ⟨a, ha⟩ := hf (f₂ b)
      exact ⟨⟨(a, b), ha⟩, rfl⟩
    · intro a b h
      refine ⟨⟨(a, b), h⟩, ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨⟨a', b'⟩, h'⟩ ⟨h1, h2⟩
      have h1' : a' = a := h1
      have h2' : b' = b := h2
      subst h1' h2'
      rfl
    · intro r'
      obtain ⟨a, ha⟩ := hf r'
      exact ⟨a, 0, by rw [map_zero, sub_zero, ha]⟩
  · intro R R' _ _ f M _ _ M' _ _ B hf m'
    obtain ⟨l, hl⟩ := B.span m'
    subst hl
    induction l with
    | nil => exact ⟨0, B.map_zero⟩
    | cons p l ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨r, hr⟩ := hf p.1
      refine ⟨r • p.2 + x, ?_⟩
      rw [B.map_add, B.map_smul, hr, hx]
      rfl
  · intro R R' _ _ f M _ _ M' _ _ B hM
    have key : ∀ m' : M', m' = 0 := by
      intro m'
      obtain ⟨l, hl⟩ := B.span m'
      subst hl
      induction l with
      | nil => rfl
      | cons p l ih =>
        show p.1 • B.toFun p.2 + _ = 0
        rw [ih, @Subsingleton.elim M hM p.2 0, B.map_zero, smul_zero, add_zero]
    exact ⟨fun a b => by rw [key a, key b]⟩
  · intro C D F R M
    exact ⟨⟨M.1, M.2, M.3, M.4, fun Y => M.8 Y (P3 _ (M.7 Y)), M.5⟩⟩
  · have ns : ¬ Subsingleton (ZMod 2) := fun hs =>
      absurd (@Subsingleton.elim _ hs (0 : ZMod 2) 1) (by decide)
    have ns2 : ¬ Subsingleton (ZMod 2 × ZMod 2) := fun hs =>
      absurd (@Subsingleton.elim _ hs ((0, 0) : ZMod 2 × ZMod 2) (1, 0)) (by decide)
    refine ⟨⟨fun _ => ZMod 2, fun _ => ZMod 2, fun _ => ZMod 2 × ZMod 2,
      fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => AddMonoidHom.inl (ZMod 2) (ZMod 2), fun _ => AddMonoidHom.inr (ZMod 2) (ZMod 2),
      fun _ => by decide, fun n h => absurd (h (n - 1) (by omega)).1 ns,
      fun n h _ => absurd (h (n - 1) (by omega)).1 ns⟩, ?_⟩
    intro _
    exact ⟨ns, ns, ns2⟩
