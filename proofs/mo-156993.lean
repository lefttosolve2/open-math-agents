import OMAStatements.S_mo_156993
import Mathlib

/-!
Disproof. Take `κ = ℵ₀`, `μ = 2 ^ ℵ₀`, a point `x0` of `κ.out` and the conditions
`pt m = {x0 ↦ m}`. They form an antichain `P` of size `μ` in which `a ≤ b` forces `a = b`, so
every chain has at most one element and `P` is trivially `<κ`-closed. But `P` is atomic while
`Coll` is atomless: if both embedded densely in `R`, pick `f c ≤ e a`, two incompatible
one-point extensions `c1, c2` of `c`, and `a1, a2` with `e ai ≤ f ci`. Then `e ai ≤ e a`, so
`ai` is compatible with `a`, hence `ai = a`; so `e a` lies below both `f c1` and `f c2`,
contradicting that `f` preserves incompatibility.
-/

open Cardinal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156993.main) := by
  intro h
  classical
  obtain ⟨K, hK⟩ : ∃ K : Cardinal.{0}, K = ℵ₀ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Cardinal.{0}, M = 2 ^ ℵ₀ := ⟨_, rfl⟩
  have hKinf : Infinite K.out := Cardinal.infinite_iff.2 (by rw [Cardinal.mk_out, hK])
  have hMnt : Nontrivial M.out := Cardinal.one_lt_iff_nontrivial.1 (by
    rw [Cardinal.mk_out, hM]
    exact Cardinal.one_lt_aleph0.trans (Cardinal.cantor _))
  obtain ⟨x0⟩ : Nonempty K.out := inferInstance
  obtain ⟨m1, m2, hm⟩ := exists_pair_ne M.out
  have hfinK : ∀ p : K.out → Option M.out, (OMA.S_mo_156993.supp p).Finite →
      #(OMA.S_mo_156993.supp p) < K := fun p hp =>
    (Cardinal.lt_aleph0_iff_set_finite.2 hp).trans_eq hK.symm
  let pt : M.out → OMA.S_mo_156993.Coll K M := fun m =>
    ⟨fun x => if x = x0 then some m else none, hfinK _ ((Set.finite_singleton x0).subset
      fun x hx => Set.mem_singleton_iff.2 (by
        by_contra hne
        exact hx (if_neg hne)))⟩
  have hpt : ∀ a b : M.out, (pt a).1 x0 = (pt b).1 x0 → a = b := by
    intro a b hab
    have h2 : (if x0 = x0 then some a else none) = (if x0 = x0 then some b else none) := hab
    simpa using h2
  have hpt_inj : Function.Injective pt := fun a b hab =>
    hpt a b (congrArg (fun p : OMA.S_mo_156993.Coll K M => p.1 x0) hab)
  have hle : ∀ a b, OMA.S_mo_156993.CollLE (pt a) (pt b) → a = b := by
    intro a b hab
    exact hpt a b (hab x0 (show (if x0 = x0 then some b else none) ≠ none by simp))
  let P : Set (OMA.S_mo_156993.Coll K M) := Set.range pt
  have hsub : ∀ a b : P, OMA.S_mo_156993.SubLE P a b → a = b := by
    rintro ⟨_, α, rfl⟩ ⟨_, β, rfl⟩ hab
    have := hle α β hab
    subst this
    rfl
  have hclosed : OMA.S_mo_156993.LtClosed K (OMA.S_mo_156993.SubLE P) := by
    intro C hC _
    rcases C.eq_empty_or_nonempty with hCe | ⟨c0, hc0⟩
    · exact ⟨⟨pt m1, m1, rfl⟩, fun c hc => absurd (hCe ▸ hc) (Set.notMem_empty c)⟩
    · refine ⟨c0, fun c hc => ?_⟩
      by_cases hcc : c0 = c
      · subst hcc
        exact fun x _ => rfl
      · rcases hC hc0 hc hcc with h1 | h1
        · exact h1
        · have := hsub c c0 h1
          subst this
          exact fun x _ => rfl
  have hcard : #P = M := by
    rw [Cardinal.mk_range_eq pt hpt_inj, Cardinal.mk_out]
  obtain ⟨R, rR, hrefl, htrans, e, f, ⟨_, he2, he3⟩, ⟨hf1, hf2, hf3⟩⟩ :=
    h K M (by rw [hK]) (by rw [hK]; exact Cardinal.isRegular_aleph0)
      (by rw [hK, hM]; exact Cardinal.cantor _) P hclosed hcard
  let a : P := ⟨pt m1, m1, rfl⟩
  obtain ⟨c, hc⟩ := hf3 (e a)
  have hfin : (OMA.S_mo_156993.supp c.1).Finite :=
    Cardinal.lt_aleph0_iff_set_finite.1 (c.2.trans_eq hK)
  obtain ⟨x, hx⟩ := hfin.exists_notMem
  let ext : M.out → OMA.S_mo_156993.Coll K M := fun m =>
    ⟨Function.update c.1 x (some m), hfinK _ ((hfin.insert x).subset fun y hy => by
      by_cases hyx : y = x
      · exact Or.inl hyx
      · right
        have hy' : Function.update c.1 x (some m) y ≠ none := hy
        rw [Function.update_of_ne hyx] at hy'
        exact hy')⟩
  have hext_le : ∀ m, OMA.S_mo_156993.CollLE (ext m) c := by
    intro m y hy
    have hyx : y ≠ x := fun hh => hx (by rw [← hh]; exact hy)
    show Function.update c.1 x (some m) y = c.1 y
    rw [Function.update_of_ne hyx]
  have hincomp : ¬ OMA.S_mo_156993.Compat OMA.S_mo_156993.CollLE (ext m1) (ext m2) := by
    rintro ⟨d, hd1, hd2⟩
    have h1 := hd1 x (show Function.update c.1 x (some m1) x ≠ none by simp)
    have h2 := hd2 x (show Function.update c.1 x (some m2) x ≠ none by simp)
    have h3 : Function.update c.1 x (some m1) x = Function.update c.1 x (some m2) x :=
      h1.symm.trans h2
    simp only [Function.update_self, Option.some.injEq] at h3
    exact hm h3
  have heq : ∀ m, ∀ a' : P, rR (e a') (f (ext m)) → a' = a := by
    intro m a' ha'
    have hchain : rR (e a') (e a) := htrans ha' (htrans (hf1 _ _ (hext_le m)) hc)
    by_contra hne
    apply he2 a' a ?_ ⟨e a', hrefl _, hchain⟩
    rintro ⟨d, hd1, hd2⟩
    exact hne ((hsub d a' hd1).symm.trans (hsub d a hd2))
  obtain ⟨a1, ha1⟩ := he3 (f (ext m1))
  obtain ⟨a2, ha2⟩ := he3 (f (ext m2))
  rw [heq m1 a1 ha1] at ha1
  rw [heq m2 a2 ha2] at ha2
  exact hf2 (ext m1) (ext m2) hincomp ⟨e a, ha1, ha2⟩
