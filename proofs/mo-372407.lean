import OMAStatements.S_mo_372407
import Mathlib
open OMA.S_mo_372407
private theorem allTuples {H X : Type*} [Group H] (ρ : H →* Equiv.Perm X)
    (hr : ∀ n : ℕ, ∃ R : Finset (Fin n ↪ X),
      ∀ x : Fin n ↪ X, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j))
    (n : ℕ) : ∃ R : Finset (Fin n → X),
      ∀ x : Fin n → X, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j) := by
  classical
  choose R hR using hr
  let T : Fin (n+1) → Finset (Fin n → X) := fun m =>
    ((R m).product (Finset.univ : Finset (Fin n → Fin m))).image
      (fun z => fun j => z.1 (z.2 j))
  refine ⟨Finset.univ.biUnion T, ?_⟩
  intro x
  let f : Fin n → Set.range x := fun j => ⟨x j, ⟨j, rfl⟩⟩
  have hf : Function.Surjective f := by rintro ⟨_, j, rfl⟩; exact ⟨j, rfl⟩
  letI : Fintype (Set.range x) := Fintype.ofSurjective f hf
  have hc : Fintype.card (Set.range x) ≤ n := by
    simpa using Fintype.card_le_of_surjective f hf
  let m : Fin (n+1) := ⟨_, Nat.lt_succ_of_le hc⟩
  let e : Set.range x ≃ Fin m := Fintype.equivFin _
  let a : Fin m ↪ X := ⟨fun j => (e.symm j).1, Subtype.val_injective.comp e.symm.injective⟩
  obtain ⟨b, hb, h, hh⟩ := hR m a
  refine ⟨fun j => b (e (f j)), ?_, h, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(b, e ∘ f), Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩, rfl⟩⟩
  · intro j
    simpa [a, f] using hh (e (f j))
private theorem prodRep {K Q X Y : Type*} [Group K] [Group Q]
    (ρ : K →* Equiv.Perm X) (σ : Q →* Equiv.Perm Y)
    (e : ℕ ≃ X × Y) (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
    (rρ : ∀ n, ∃ R : Finset (Fin n → X),
      ∀ x : Fin n → X, ∃ y ∈ R, ∃ h : K, ∀ j, x j = ρ h (y j))
    (rσ : ∀ n, ∃ R : Finset (Fin n → Y),
      ∀ x : Fin n → Y, ∃ y ∈ R, ∃ h : Q, ∀ j, x j = σ h (y j)) :
    Oligomorphic (K × Q) := by
  classical
  let τ : K × Q →* Equiv.Perm ℕ := {
    toFun := fun h => (e.trans ((ρ h.1).prodCongr (σ h.2))).trans e.symm
    map_one' := by ext x; simp
    map_mul' := by intro a b; ext x; simp [Prod.map, Function.comp_def] }
  refine ⟨τ, ?_, ?_⟩
  · intro a b hab
    have hh (z : X × Y) : (ρ a.1 z.1, σ a.2 z.2) = (ρ b.1 z.1, σ b.2 z.2) := by
      simpa [τ, Prod.map] using congrArg (fun t : Equiv.Perm ℕ => e (t (e.symm z))) hab
    refine Prod.ext (hρ (Equiv.ext fun x => ?_)) (hσ (Equiv.ext fun y => ?_))
    · exact congrArg Prod.fst (hh (x, (e 0).2))
    · exact congrArg Prod.snd (hh ((e 0).1, y))
  · intro n
    obtain ⟨A, hA⟩ := rρ n
    obtain ⟨B, hB⟩ := rσ n
    let S := (A.product B).filter (fun z => Function.Injective (fun j => (z.1 j, z.2 j)))
    let E (z : {z // z ∈ S}) : Fin n ↪ ℕ :=
      ⟨fun j => e.symm (z.val.1 j, z.val.2 j),
        e.symm.injective.comp (Finset.mem_filter.mp z.property).2⟩
    refine ⟨S.attach.image E, ?_⟩
    intro x
    obtain ⟨a, ha, k, hk⟩ := hA (fun j => (e (x j)).1)
    obtain ⟨b, hb, q, hq⟩ := hB (fun j => (e (x j)).2)
    have he j : e (x j) = (ρ k (a j), σ q (b j)) := Prod.ext (hk j) (hq j)
    have hi : Function.Injective (fun j => (a j, b j)) := by
      intro u v huv
      apply x.injective
      apply e.injective
      rw [he u, he v]
      exact congrArg (fun z : X × Y => (ρ k z.1, σ q z.2)) huv
    let z : {z // z ∈ S} := ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, hi⟩⟩
    refine ⟨E z, Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, rfl⟩, (k,q), ?_⟩
    intro j
    simpa [τ, E, z] using congrArg e.symm (he j)
theorem OMA.solution : type_of% @OMA.S_mo_372407.main := by
  classical
  intro K G Q _ _ _ _ _ _ i p hi hp hex hQ hK hs
  obtain ⟨s, hps, hc⟩ := hs
  have hps' (q : Q) : p (s q) = q := DFunLike.congr_fun hps q
  have hpi (k : K) : p (i k) = 1 := by
    have h : i k ∈ p.ker := hex ▸ ⟨k, rfl⟩
    exact h
  let f : K × Q →* G := {
    toFun := fun x => i x.1 * s x.2
    map_one' := by simp
    map_mul' := by
      intro a b
      change i (a.1 * b.1) * s (a.2 * b.2) = (i a.1 * s a.2) * (i b.1 * s b.2)
      simp only [map_mul]
      rw [← mul_assoc, mul_assoc (i a.1), (hc b.1 a.2).eq, mul_assoc, mul_assoc]
      simp only [mul_assoc] }
  have hf (x : K × Q) : p (f x) = x.2 := by simp [f, hpi, hps']
  let g : K × Q ≃* G := MulEquiv.ofBijective f ⟨by
      intro a b hab
      have h₂ : a.2 = b.2 := by simpa only [hf] using congrArg p hab
      refine Prod.ext (hi ?_) h₂
      change i a.1 * s a.2 = i b.1 * s b.2 at hab
      rw [h₂] at hab
      exact mul_right_cancel hab,
    by
      intro x
      have hx : x * (s (p x))⁻¹ ∈ p.ker := by simp [hps']
      rw [← hex] at hx
      obtain ⟨k,hk⟩ := hx
      exact ⟨(k,p x), by change i k * s (p x) = x; rw [hk]; simp⟩⟩
  obtain ⟨σ, hσ, rσ⟩ := hQ
  have H : Oligomorphic (K × Q) := by
    rcases hK with hfin | ⟨ρ, hρ, rρ⟩
    · letI : Finite K := hfin
      letI : Fintype K := Fintype.ofFinite K
      let ρ : K →* Equiv.Perm K := MulAction.toPermHom K K
      obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ K × ℕ))
      exact prodRep ρ σ e (by
        intro a b h
        simpa [ρ] using DFunLike.congr_fun h (1 : K)) hσ
        (fun n => ⟨Finset.univ, fun x => ⟨x, Finset.mem_univ _, 1, by simp⟩⟩)
        (allTuples σ rσ)
    · obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ ℕ × ℕ))
      exact prodRep ρ σ e hρ hσ (allTuples ρ rρ) (allTuples σ rσ)
  obtain ⟨τ, hτ, rτ⟩ := H
  refine ⟨τ.comp g.symm.toMonoidHom, hτ.comp g.symm.injective, ?_⟩
  intro n
  obtain ⟨R, hR⟩ := rτ n
  refine ⟨R, fun x => ?_⟩
  obtain ⟨y, hy, h, hh⟩ := hR x
  exact ⟨y, hy, g h, by simpa using hh⟩
