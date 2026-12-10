import OMAStatements.S_mo_65381
import Mathlib

-- Problem: mo-65381
-- Upstream: https://mathoverflow.net/questions/65381
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_65381

open Cardinal Set
open scoped Ordinal
open OMA.S_mo_65381 (HasAlmostDisjointFamily)

private theorem transport_family {α β : Type} {lam kap : Cardinal.{0}}
    (e : lam.out ↪ α) (j : β ↪ kap.out) (f : α → α → β)
    (hf : ∀ a b : α, a ≠ b → {x | f a x = f b x}.Finite) :
    HasAlmostDisjointFamily lam kap := by
  refine ⟨fun a x => j (f (e a) (e x)), ?_⟩
  intro a b hab
  exact ((hf (e a) (e b) (fun h => hab (e.injective h))).preimage_embedding e).subset
    (fun _ hx => j.injective hx)

private theorem double_succ_bound (kap : Cardinal.{0}) (hkap : ℵ₀ ≤ kap) :
    ¬ HasAlmostDisjointFamily (Order.succ (Order.succ kap)) kap := by
  classical
  intro ⟨f, hf⟩
  let c := Order.succ kap
  have hkc : kap < c := Order.lt_succ kap
  have hcc : c < Order.succ c := Order.lt_succ c
  obtain ⟨e⟩ : Nonempty (c.out ↪ (Order.succ c).out) := by
    apply (Cardinal.le_def _ _).mp
    simpa only [mk_out] using hcc.le
  let A (p : c.out × c.out) : Set (Order.succ c).out :=
    {x | p.1 ≠ p.2 ∧ f (e p.1) x = f (e p.2) x}
  have finiteA (p : c.out × c.out) : (A p).Finite := by
    by_cases h : p.1 = p.2
    · simp [A, h]
    · exact (hf (e p.1) (e p.2) (fun hp => h (e.injective hp))).subset
        (fun _ hx => hx.2)
  -- Each column has a collision among the selected c rows.
  have covers : (⋃ p, A p) = Set.univ := by
    apply eq_univ_of_forall
    intro x
    have h : ¬ Function.Injective (fun i : c.out => f (e i) x) := by
      intro hinj
      have hle : c ≤ kap := by
        simpa only [mk_out] using mk_le_of_injective hinj
      exact hkc.not_ge hle
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, heq, hne⟩ := h
    exact mem_iUnion.mpr ⟨(i, j), hne, heq⟩
  have hprod : #(c.out × c.out) = c := by
    rw [mk_prod, lift_id, mk_out, mul_eq_self (hkap.trans hkc.le)]
  have hsup : (⨆ p, #(A p)) ≤ (ℵ₀ : Cardinal.{0}) := by
    apply ciSup_le'
    intro p
    have : Finite (A p) := (finiteA p).to_subtype
    exact mk_le_aleph0
  have hle := (mk_iUnion_le A).trans (mul_le_mul_right hsup #(c.out × c.out))
  rw [covers, mk_univ, mk_out, hprod, mul_eq_left (hkap.trans hkc.le)
    (hkap.trans hkc.le) aleph0_ne_zero] at hle
  exact hcc.not_ge hle

private theorem power_bound (kap lam : Cardinal.{0}) (hkap : ℵ₀ ≤ kap)
    (hpow : kap ^ ℵ₀ < lam) : ¬ HasAlmostDisjointFamily lam kap := by
  intro ⟨f, hf⟩
  have hlam : ℵ₀ ≤ lam :=
    (hkap.trans (self_le_power kap one_le_aleph0)).trans hpow.le
  obtain ⟨e⟩ : Nonempty (ℕ ↪ lam.out) := by
    apply (Cardinal.le_def _ _).mp
    simpa only [mk_nat, mk_out] using hlam
  -- Agreement on the selected countably infinite set forces the rows to coincide.
  have hinj : Function.Injective (fun a : lam.out => fun n : ℕ => f a (e n)) := by
    intro a b hab
    by_contra hne
    have hfin := (hf a b hne).preimage_embedding e
    have huniv : (univ : Set ℕ).Finite := hfin.subset (fun n _ => congrFun hab n)
    exact infinite_univ.not_finite huniv
  have hle := mk_le_of_injective hinj
  rw [mk_out, mk_arrow, lift_id, lift_id, mk_out, mk_nat] at hle
  exact hpow.not_ge hle

private theorem prefix_agreement {r s : ℕ → Bool} {m n k : ℕ}
    (h : List.ofFn (fun i : Fin m => r i) = List.ofFn (fun i : Fin n => s i))
    (hk : k < m) : r k = s k := by
  have hmn : m = n := by simpa only [List.length_ofFn] using congrArg List.length h
  subst n
  exact congrFun (List.ofFn_injective h) ⟨k, hk⟩

private theorem prefix_family {α : Type} [LinearOrder α]
    (index : ∀ a : α, Set.Iic a ↪ ℕ) (seq : α ↪ (ℕ → Bool)) :
    ∃ f : α → α → (ℕ ⊕ List Bool),
      ∀ a b, a ≠ b → {x | f a x = f b x}.Finite := by
  classical
  -- At column x the rows up to x use distinct indices. Later rows use prefixes.
  let f (a x : α) : ℕ ⊕ List Bool :=
    if h : a ≤ x then Sum.inl (index x ⟨a, h⟩)
    else Sum.inr (List.ofFn (fun i : Fin (index a ⟨x, (lt_of_not_ge h).le⟩) => seq a i))
  refine ⟨f, ?_⟩
  have ordered (a b : α) (hab : a < b) : {x | f a x = f b x}.Finite := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, seq a k ≠ seq b k := by
      by_contra h
      push Not at h
      exact hab.ne (seq.injective (funext h))
    -- Equal prefixes cannot include position k, so only finitely many columns can agree.
    have hfin : {x : Set.Iic a | index a x ≤ k}.Finite :=
      (Set.finite_Iic k).preimage_embedding (index a)
    refine (hfin.image Subtype.val).subset ?_
    intro x hx
    change f a x = f b x at hx
    by_cases hax : a ≤ x
    · by_cases hbx : b ≤ x
      · have heq : index x ⟨a, hax⟩ = index x ⟨b, hbx⟩ := by
          simpa only [f, dif_pos hax, dif_pos hbx, Sum.inl.injEq] using hx
        exact (hab.ne (congrArg Subtype.val ((index x).injective heq))).elim
      · simp only [f, dif_pos hax, dif_neg hbx, reduceCtorEq] at hx
    · have hbx : ¬ b ≤ x := fun h => hax (hab.le.trans h)
      simp only [f, dif_neg hax, dif_neg hbx, Sum.inr.injEq] at hx
      refine ⟨⟨x, (lt_of_not_ge hax).le⟩, ?_, rfl⟩
      exact le_of_not_gt (fun hm => hk (prefix_agreement hx hm))
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact ordered a b h
  · exact (ordered b a h).subset (fun _ hx => Eq.symm hx)

private theorem aleph_one_family : HasAlmostDisjointFamily (Order.succ ℵ₀) ℵ₀ := by
  let c : Cardinal.{0} := Order.succ ℵ₀
  let α := c.ord.ToType
  have hc : ℵ₀ < c := Order.lt_succ ℵ₀
  have hα : #α = c := mk_ord_toType c
  have hinit : Cardinal.ord #α = typeLT α := by
    rw [hα, Ordinal.type_toType]
  have hi (a : α) : Nonempty (Set.Iic a ↪ ℕ) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_nat]
    apply Order.le_of_lt_succ
    simpa only [hα] using mk_Iic_lt a hinit (hα.symm ▸ hc.le)
  obtain ⟨seq⟩ : Nonempty (α ↪ (ℕ → Bool)) := by
    apply (Cardinal.le_def _ _).mp
    rw [hα, mk_arrow, lift_id, lift_id, mk_bool, mk_nat]
    exact Order.succ_le_of_lt (cantor ℵ₀)
  obtain ⟨f, hf⟩ := prefix_family (fun a => Classical.choice (hi a)) seq
  obtain ⟨e⟩ : Nonempty (c.out ↪ α) := by
    exact (Cardinal.le_def _ _).mp (by rw [mk_out, hα])
  obtain ⟨j⟩ : Nonempty ((ℕ ⊕ List Bool) ↪ (ℵ₀ : Cardinal.{0}).out) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_out]
    exact mk_le_aleph0
  exact transport_family e j f hf

end OMA.Aux_mo_65381

open Cardinal OMA.Aux_mo_65381 in
theorem OMA.solution : type_of% @OMA.S_mo_65381.main := by
  refine ⟨?_, ?_, double_succ_bound, power_bound, aleph_one_family⟩
  · intro kap
    refine ⟨fun a _ => a, ?_⟩
    intro a b hab
    exact Set.finite_empty.subset (fun _ hx => (hab hx).elim)
  · intro mu lam kap hle hf
    obtain ⟨e⟩ : Nonempty (mu.out ↪ lam.out) := by
      exact (Cardinal.le_def _ _).mp (by simpa only [mk_out] using hle)
    obtain ⟨f, hf⟩ := hf
    exact transport_family e (Function.Embedding.refl _) f hf
