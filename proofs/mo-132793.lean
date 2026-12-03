import OMAStatements.S_mo_132793
import Mathlib

/-!
The generated closed language is the reflexive-transitive closure of one-step rewriting, which
is closed under contexts by lifting each step. The Galois connections are unfoldings of the
definitions: a closed language containing the rules contains every rewrite chain, and both sides
of the third connection say that every rule of `G` is sound for every language of `S`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132793.main := by
  intro α
  have hctx : ∀ (G : OMA.S_mo_132793.Grammar α) (x y : List α),
      Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) x y → ∀ p q : List α,
      Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) (p ++ x ++ q) (p ++ y ++ q) := by
    intro G x y h p q
    refine Relation.ReflTransGen.lift (fun w => p ++ w ++ q) ?_ x y h
    rintro a b ⟨l, r, p', q', hlr, rfl, rfl⟩
    exact ⟨l, r, p ++ p', q' ++ q, hlr, by simp, by simp⟩
  let generate : OMA.S_mo_132793.Grammar α → OMA.S_mo_132793.ClosedLanguage α := fun G =>
    ⟨{xy | Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) xy.1 xy.2},
      fun _ => Relation.ReflTransGen.refl,
      fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2,
      fun x y h p q => hctx G x y h p q⟩
  refine ⟨generate, fun G x y => Iff.rfl, ?_, ?_⟩
  · intro G L
    constructor
    · intro h
      have h' : (generate G).val ⊆ L.val := h
      rintro ⟨l, r⟩ hr
      exact h' (Relation.ReflTransGen.single ⟨l, r, [], [], hr, by simp, by simp⟩)
    · intro h
      obtain ⟨hrefl, htrans, hctxL⟩ := L.property
      show (generate G).val ⊆ L.val
      rintro ⟨x, y⟩ hxy
      change Relation.ReflTransGen _ x y at hxy
      induction hxy with
      | refl => exact hrefl x
      | tail _ hst ih =>
        obtain ⟨l, r, p, q, hlr, rfl, rfl⟩ := hst
        exact htrans _ _ _ ih (hctxL l r (h hlr) p q)
  · intro G S
    rw [OrderDual.toDual_le]
    constructor
    · intro h rule hr L hL
      have hL' : L ∈ OMA.S_mo_132793.models G := h hL
      exact hL' rule hr
    · intro h L hL rule hr
      have hr' : rule ∈ OMA.S_mo_132793.theory (OrderDual.ofDual S) := h hr
      exact hr' L hL
