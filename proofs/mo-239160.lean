import OMAStatements.S_mo_239160
import Mathlib

/-! Proof. The Latin hypotheses are not needed. Write `φ t = fun i => p i (t (s i))`; it is injective
since `s` and every `p i` are bijections.

(→) Given `U = M.image φ`, take `b i x y = decide (y = p i x)` (permutation bits) and
`marked = M.filter (φ · ∈ L)`. Then `decode M s b = M.image φ = U`; `U ∩ L = marked.image φ`, so
`k ≤ #(U ∩ L) = #marked`; and if `u ∉ L` then `u ≠ φ t` for `t ∈ marked`, so some bit is false.

(←) Permutation bits are the graphs of permutations `p i`; then `decode M s b = M.image φ`, so `U`
is in the main class of `M`. For `t ∈ marked`, `φ t ∈ L` (otherwise some bit `b i (t (s i)) (φ t i)`
would be false, but it is true by definition of `p i`), so `marked.image φ ⊆ U ∩ L` and
`k ≤ #marked = #(marked.image φ) ≤ #(U ∩ L)`. -/

namespace OMA.P239160

open OMA.S_mo_239160

theorem perm_of_bits (b : Bits) (hb : PermBits b) (i : Ax) :
    ∃ p : Equiv.Perm V, ∀ x y, b i x y = true ↔ y = p x := by
  classical
  choose f hf using fun x => (hb.1 i x).exists
  have hinj : Function.Injective f := by
    intro x x' h
    exact (hb.2 i (f x)).unique (hf x) (by rw [h]; exact hf x')
  refine ⟨Equiv.ofBijective f hinj.bijective_of_finite, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hb.1 i x).unique h (hf x)
  · rw [h]
    exact hf x

theorem phi_inj (s : Equiv.Perm Ax) (p : Ax → Equiv.Perm V) :
    Function.Injective (fun (t : T) (i : Ax) => p i (t (s i))) := by
  intro t t' h
  funext j
  have := congrFun h (s.symm j)
  simp only [Equiv.apply_symm_apply] at this
  exact (p (s.symm j)).injective this

end OMA.P239160

open OMA.S_mo_239160 OMA.P239160 in
theorem OMA.solution : type_of% @OMA.S_mo_239160.main := by
  intro L M _ _ U k
  classical
  constructor
  · rintro ⟨⟨s, p, rfl⟩, hk⟩
    have hφ := phi_inj s p
    refine ⟨s, fun i x y => decide (y = p i x),
      M.filter (fun t => (fun i => p i (t (s i))) ∈ L), ⟨⟨?_, ?_⟩, Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
    · intro i x
      exact ⟨p i x, by simp, fun y hy => by simpa using hy⟩
    · intro i y
      refine ⟨(p i).symm y, by simp, fun x hx => ?_⟩
      simp only [decide_eq_true_eq] at hx
      rw [hx]
      simp
    · calc k ≤ (M.image (fun t i => p i (t (s i))) ∩ L).card := hk
        _ = ((M.filter (fun t => (fun i => p i (t (s i))) ∈ L)).image
              (fun t i => p i (t (s i)))).card := by
          congr 1
          ext u
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨⟨t, ht, rfl⟩, hu⟩
            exact ⟨t, ⟨ht, hu⟩, rfl⟩
          · rintro ⟨t, ⟨ht, hu⟩, rfl⟩
            exact ⟨⟨t, ht, rfl⟩, hu⟩
        _ = (M.filter (fun t => (fun i => p i (t (s i))) ∈ L)).card :=
          Finset.card_image_of_injective _ hφ
    · intro t ht u hu
      rw [Finset.mem_filter] at ht
      by_contra hall
      push Not at hall
      apply hu
      have hut : u = fun i => p i (t (s i)) := by
        funext i
        simpa using hall i
      rw [hut]
      exact ht.2
    · ext u
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, h⟩
        exact ⟨t, ht, funext fun i => (h i).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, fun i => rfl⟩
  · rintro ⟨s, b, marked, ⟨hb, hsub, hk, hfeas⟩, rfl⟩
    choose p hp using perm_of_bits b hb
    have hφ := phi_inj s p
    have hdec : decode M s b = M.image (fun t i => p i (t (s i))) := by
      ext u
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hp]
      constructor
      · rintro ⟨t, ht, h⟩
        exact ⟨t, ht, funext fun i => (h i).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, fun i => rfl⟩
    rw [hdec]
    refine ⟨⟨s, p, rfl⟩, ?_⟩
    calc k ≤ marked.card := hk
      _ = (marked.image (fun t i => p i (t (s i)))).card :=
        (Finset.card_image_of_injective _ hφ).symm
      _ ≤ (M.image (fun t i => p i (t (s i))) ∩ L).card := by
        apply Finset.card_le_card
        intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (hsub ht), ?_⟩
        by_contra hnot
        obtain ⟨i, hi⟩ := hfeas t ht _ hnot
        have := (hp i (t (s i)) (p i (t (s i)))).mpr rfl
        rw [hi] at this
        exact Bool.false_ne_true this
