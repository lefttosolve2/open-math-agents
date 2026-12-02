import OMAStatements.S_mo_400792
import Mathlib

/-!
Proof for mo-400792. (1) The trivial group: its normal closure in `N` is `⊥`, so `N` is trivial.
(2) `G = Perm (ULift Bool)`, embedded in `Perm X`, `X = ULift Bool ⊕ κ.out`, by
`σ ↦ sumCongr σ 1`, landing in `N = closure {swaps of X}` (the finitary symmetric group). Inside
`N`, conjugating the swap `t = (a₀ b₀)` by swaps (which lie in `N`) gives every swap
(`swap_mul_swap_mul_swap`), so the normal closure is `⊤`; and `a ↦ swap a₀ (inr a)` embeds `κ.out`
into `N`.
-/

open Equiv Equiv.Perm

universe u

private lemma part1 : ∃ (G : Type u) (_ : Group G), ∃ κ : Cardinal.{u},
      ∀ (N : Type u) (_ : Group N) (f : G →* N), Function.Injective f →
        Subgroup.normalClosure (Set.range f) = ⊤ → Cardinal.mk N ≤ κ := by
  refine ⟨PUnit.{u+1}, inferInstance, 1, fun N _ f _ hf => ?_⟩
  have hle : Subgroup.normalClosure (Set.range f) ≤ ⊥ := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    have : x = 1 := rfl
    rw [this, map_one]
  rw [hf] at hle
  rw [Cardinal.le_one_iff_subsingleton]
  constructor
  intro x y
  have hx : x ∈ (⊥ : Subgroup N) := hle (Subgroup.mem_top x)
  have hy : y ∈ (⊥ : Subgroup N) := hle (Subgroup.mem_top y)
  rw [Subgroup.mem_bot] at hx hy
  rw [hx, hy]

private lemma part2 : ∃ (G : Type u) (_ : Group G), ∀ κ : Cardinal.{u},
      ∃ (N : Type u) (_ : Group N) (f : G →* N), Function.Injective f ∧
        Subgroup.normalClosure (Set.range f) = ⊤ ∧ κ ≤ Cardinal.mk N := by
  refine ⟨Perm (ULift.{u} Bool), inferInstance, fun κ => ?_⟩
  classical
  let X : Type u := ULift.{u} Bool ⊕ κ.out
  let H : Subgroup (Perm X) := Subgroup.closure {σ | σ.IsSwap}
  let f0 : Perm (ULift.{u} Bool) →* Perm X :=
    (sumCongrHom (ULift.{u} Bool) κ.out).comp (MonoidHom.inl _ _)
  have hf0 : ∀ σ, f0 σ = sumCongr σ 1 := fun σ => rfl
  have hswap : ∀ x y : X, x ≠ y → swap x y ∈ H := fun x y hxy =>
    Subgroup.subset_closure ⟨x, y, hxy, rfl⟩
  have hrange : ∀ σ, f0 σ ∈ H := by
    intro σ
    have hσ : σ ∈ Subgroup.closure {σ : Perm (ULift.{u} Bool) | σ.IsSwap} := by
      rw [closure_isSwap]; exact Subgroup.mem_top _
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, hab, rfl⟩ := hx
      rw [hf0, sumCongr_swap_one]
      exact hswap _ _ (Sum.inl_injective.ne hab)
    | one => rw [map_one]; exact H.one_mem
    | mul x y _ _ hx hy => rw [map_mul]; exact H.mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact H.inv_mem hx
  let f : Perm (ULift.{u} Bool) →* H := f0.codRestrict H hrange
  have hfinj : Function.Injective f := by
    intro σ τ h
    have h' : Perm.sumCongr σ (1 : Perm κ.out) = Perm.sumCongr τ 1 := by
      have := congrArg Subtype.val h
      exact this
    ext x
    have := DFunLike.congr_fun h' (Sum.inl x)
    simp only [Perm.sumCongr_apply, Sum.map_inl] at this
    exact congrArg ULift.down (Sum.inl_injective this)
  set K := Subgroup.normalClosure (Set.range f) with hK
  have hKn : K.Normal := Subgroup.normalClosure_normal
  let a0 : X := Sum.inl (ULift.up false)
  let b0 : X := Sum.inl (ULift.up true)
  have hab0 : a0 ≠ b0 := Sum.inl_injective.ne (fun h => Bool.false_ne_true (congrArg ULift.down h))
  have ht : (⟨swap a0 b0, hswap _ _ hab0⟩ : H) ∈ K := by
    apply Subgroup.subset_normalClosure
    refine ⟨swap (ULift.up false) (ULift.up true), ?_⟩
    apply Subtype.ext
    show f0 _ = _
    rw [hf0, sumCongr_swap_one]
  have conj : ∀ (g n : Perm X) (hg : g ∈ H) (hn : n ∈ H), (⟨n, hn⟩ : H) ∈ K →
      (⟨g * n * g⁻¹, H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)⟩ : H) ∈ K := by
    intro g n hg hn h
    have := hKn.conj_mem _ h ⟨g, hg⟩
    exact this
  have stepA : ∀ c : X, ∀ hc : c ≠ a0, (⟨swap a0 c, hswap _ _ (Ne.symm hc)⟩ : H) ∈ K := by
    intro c hc
    by_cases hcb : c = b0
    · subst hcb; exact ht
    · have h := conj (swap b0 c) (swap a0 b0) (hswap _ _ (Ne.symm hcb)) (hswap _ _ hab0) ht
      have e : swap b0 c * swap a0 b0 * (swap b0 c)⁻¹ = swap a0 c := by
        rw [swap_inv, swap_mul_swap_mul_swap hab0 (Ne.symm hc), swap_comm]
      convert h using 2
      exact e.symm
  have stepB : ∀ x y : X, ∀ hxy : x ≠ y, (⟨swap x y, hswap _ _ hxy⟩ : H) ∈ K := by
    intro x y hxy
    by_cases hx : x = a0
    · subst hx; exact stepA y (Ne.symm hxy)
    by_cases hy : y = a0
    · subst hy
      have := stepA x hx
      convert this using 2
      exact swap_comm _ _
    · have h := conj (swap a0 x) (swap y a0) (hswap _ _ (Ne.symm hx)) (hswap _ _ hy)
        (by convert stepA y hy using 2; exact swap_comm _ _)
      have e : swap a0 x * swap y a0 * (swap a0 x)⁻¹ = swap x y := by
        rw [swap_inv, swap_mul_swap_mul_swap hy (Ne.symm hxy)]
      convert h using 2
      exact e.symm
  refine ⟨H, inferInstance, f, hfinj, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, hab, rfl⟩ := hx
      exact stepB a b hab
    | one => exact K.one_mem
    | mul x y hx hy ihx ihy => exact K.mul_mem ihx ihy
    | inv x hx ih => exact K.inv_mem ih
  · have hinj : Function.Injective (fun a : κ.out =>
        (⟨swap a0 (Sum.inr a), hswap _ _ (by simp [a0])⟩ : H)) := by
      intro a b h
      have := congrArg (fun π : H => (π : Perm X) a0) h
      simp at this
      exact Sum.inr_injective this
    have := Cardinal.mk_le_of_injective hinj
    rwa [Cardinal.mk_out] at this

theorem OMA.solution : type_of% @OMA.S_mo_400792.main := ⟨part1, part2⟩
