import OMAReductions.R_mo_346655_R1

/-!
# A degree-nine obstruction for two-planar coloring

Pulling a drawing back along a graph embedding preserves every condition
in `TwoPlanar`. Strong induction and the strict edge bound then reduce the
nine-color problem to graphs of minimum degree nine. At any degree-nine
vertex of a minimal counterexample, the neighbors use the entire palette
without repetition in every coloring of the deletion. We prove that swapping
two colors on a separated part of their induced subgraph removes this
obstruction. The remaining geometric input asks for such a separation.

The density input is the strict form of the Pach–Tóth edge bound stated in
Karpov, *An upper bound on the chromatic number of 2-planar graphs*, DMGT
43 (2023), 703–720, doi:10.7151/dmgt.2397. The second hypothesis isolates a
Kempe-chain obstruction without assuming the published nine-color theorem.
-/
namespace OMA.R_mo_346655_R1_H3_R1

open SimpleGraph OMA.S_mo_346655

private theorem twoPlanar_pullback {m n : ℕ} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin m)} (e : H ↪g G) (hG : TwoPlanar G) : TwoPlanar H := by
  obtain ⟨pos, arc, hpos, hends, hvertices, htriple, hcross⟩ := hG
  let edge := e.mapEdgeSet
  refine ⟨pos ∘ e, arc ∘ edge, hpos.comp e.injective, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨(hends (edge a)).1, ?_⟩
    rw [← Sym2.map_map]
    exact (hends (edge a)).2
  · intro a
    exact (hvertices (edge a)).mono_right (Set.range_comp_subset_range _ _)
  · intro a b c hab hac hbc
    exact htriple (edge a) (edge b) (edge c) (fun h => hab (edge.injective h))
      (fun h => hac (edge.injective h)) (fun h => hbc (edge.injective h))
  · intro a
    refine (Set.encard_mono ?_).trans (hcross (edge a))
    rintro x ⟨hx, b, hb, hxb⟩
    exact ⟨hx, edge b, fun eq => hb (edge.injective eq), hxb⟩

private theorem deletion_color {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (hG : TwoPlanar G) (ih : ∀ m < n, ∀ H : SimpleGraph (Fin m), TwoPlanar H → H.Colorable 9) :
    ∃ f : Fin n → Fin 9, ∀ a b, a ≠ v → b ≠ v → G.Adj a b → f a ≠ f b := by
  classical
  let B := {w : Fin n // w ≠ v}
  let m := Fintype.card B
  let e : Fin m ≃ B := (Fintype.equivFin B).symm
  let emb : Fin m ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let H := G.comap emb
  have hm : m < n := by
    have hn : Fintype.card B < Fintype.card (Fin n) :=
      Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        (fun hs => by obtain ⟨w, hw⟩ := hs v; exact w.property hw)
    simpa [m] using hn
  obtain ⟨color⟩ := ih m hm H (twoPlanar_pullback (SimpleGraph.Embedding.comap emb G) hG)
  refine ⟨fun w => if h : w ≠ v then color (e.symm ⟨w, h⟩) else 0, ?_⟩
  intro a b ha hb hab
  simp only [dif_pos ha, dif_pos hb]
  apply color.valid
  change G.Adj (e (e.symm ⟨a, ha⟩)).val (e (e.symm ⟨b, hb⟩)).val
  simpa only [e.apply_symm_apply] using hab

private theorem color_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (f : Fin n → Fin 9)
    (h : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → f a ≠ f b)
    (color : Fin 9) (hfree : ∀ w, G.Adj v w → f w ≠ color) : G.Colorable 9 := by
  classical
  refine ⟨Coloring.mk (fun w => if w = v then color else f w) ?_⟩
  intro a b hab
  by_cases ha : a = v
  · subst a
    simp only [if_neg hab.ne.symm]
    exact (hfree b hab).symm
  by_cases hb : b = v
  · subst b
    simp only [if_neg ha]
    exact hfree a hab.symm
  simpa only [if_neg ha, if_neg hb] using h a b ha hb hab

private theorem palette_full {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (f : Fin n → Fin 9)
    (h : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → f a ≠ f b)
    (hG : ¬ G.Colorable 9) :
    (by classical exact (G.neighborFinset v).image f = Finset.univ) := by
  classical
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hi
  exact hG (color_missing G v f h i fun w hw eq => hi
    (Finset.mem_image.mpr ⟨w, (G.mem_neighborFinset v w).2 hw, eq⟩))

private theorem kempe_extend {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (f : Fin n → Fin 9)
    (h : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y)
    (hinj : Set.InjOn f (G.neighborSet v))
    (a b : Fin n) (ha : G.Adj v a) (hb : G.Adj v b)
    (S : Set (Fin n)) (haS : a ∈ S) (hbS : b ∉ S)
    (hpart : ∀ x ∈ S, f x = f a ∨ f x = f b)
    (hclosed : ∀ x ∈ S, ∀ y, y ≠ v → G.Adj x y → (f y = f a ∨ f y = f b) → y ∈ S) :
    G.Colorable 9 := by
  classical
  let p := Equiv.swap (f a) (f b)
  let g (x : Fin n) := if x ∈ S then p (f x) else f x
  have boundary {x y : Fin n} (hx : x ∈ S) (hy : y ∉ S) (hyv : y ≠ v)
      (hxy : G.Adj x y) : p (f x) ≠ f y := by
    have hn : ¬ (f y = f a ∨ f y = f b) := fun hf => hy (hclosed x hx y hyv hxy hf)
    intro eq
    obtain hh | hh := hpart x hx
    · rw [hh, show p (f a) = f b from Equiv.swap_apply_left _ _] at eq
      exact hn (Or.inr eq.symm)
    · rw [hh, show p (f b) = f a from Equiv.swap_apply_right _ _] at eq
      exact hn (Or.inl eq.symm)
  refine color_missing G v g ?_ (f a) ?_
  · intro x y hxv hyv hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [g, if_pos hx, if_pos hy]
      exact fun he => h x y hxv hyv hxy (p.injective he)
    · simpa only [g, if_pos hx, if_neg hy] using boundary hx hy hyv hxy
    · simpa only [g, if_neg hx, if_pos hy] using (boundary hy hx hxv hxy.symm).symm
    · simpa only [g, if_neg hx, if_neg hy] using h x y hxv hyv hxy
  · intro x hx
    by_cases hs : x ∈ S
    · rw [show g x = p (f x) from if_pos hs]
      rw [← show p (f b) = f a from Equiv.swap_apply_right _ _]
      intro eq
      exact hbS (hinj hx hb (p.injective eq) ▸ hs)
    · rw [show g x = f x from if_neg hs]
      intro eq
      exact hs (hinj hx ha eq ▸ haS)

/-- The strict edge bound for nonempty two-planar graphs. -/
def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n), TwoPlanar G → G.edgeFinset.card < 5*n

/-- A separated pair in a bichromatic subgraph of a vertex deletion in the degree-nine core. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), TwoPlanar G →
    (∀ v, 9 ≤ G.degree v) → (∃ v, G.degree v = 9) →
    (∀ v : Fin n, ∃ f : Fin n → Fin 9,
      ∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y) →
    (∀ v : Fin n, G.degree v = 9 → ∀ f : Fin n → Fin 9,
      (∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y) →
      Set.InjOn f (G.neighborSet v)) →
    ∃ (v a b : Fin n) (f : Fin n → Fin 9) (S : Set (Fin n)),
      G.degree v = 9 ∧ G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ∈ S ∧ b ∉ S ∧
      (∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ S, f x = f a ∨ f x = f b) ∧
      (∀ x ∈ S, ∀ y, y ≠ v → G.Adj x y → (f y = f a ∨ f y = f b) → y ∈ S)

theorem main : H1 → H2 → OMA.R_mo_346655_R1.H3 := by
  classical
  intro density separate n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hG
    by_contra bad
    have delete (v : Fin n) := deletion_color G v hG ih
    have palette (v : Fin n) (f : Fin n → Fin 9)
        (h : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y) := palette_full G v f h bad
    have lower (v : Fin n) : 9 ≤ G.degree v := by
      obtain ⟨f, h⟩ := delete v
      have he := Finset.card_image_le (s := G.neighborFinset v) (f := f)
      simpa only [palette v f h, Finset.card_univ, Fintype.card_fin, SimpleGraph.degree] using he
    have hn : 0 < n := by
      by_contra! hz
      obtain rfl : n = 0 := by omega
      exact bad (Colorable.of_isEmpty 9)
    have exactNine : ∃ v, G.degree v = 9 := by
      by_contra! hne
      have hmin (v : Fin n) : 10 ≤ G.degree v := by have := lower v; have := hne v; omega
      have hs : 10*n ≤ ∑ v : Fin n, G.degree v := by
        simpa [Nat.mul_comm] using
          (Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hmin v)
      rw [G.sum_degrees_eq_twice_card_edges] at hs
      have he := density n hn G hG
      omega
    have injective_at (v : Fin n) (hv : G.degree v = 9) (f : Fin n → Fin 9)
        (h : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y) :
        Set.InjOn f (G.neighborSet v) := by
      rw [← G.coe_neighborFinset v]
      apply Finset.card_image_iff.mp
      rw [palette v f h, Finset.card_univ, Fintype.card_fin]
      exact hv.symm
    obtain ⟨v, a, b, f, S, hv, ha, hb, _, haS, hbS, hf, hS, hc⟩ :=
      separate n G hG lower exactNine delete injective_at
    exact bad (kempe_extend G v f hf (injective_at v hv f hf) a b ha hb S haS hbS hS hc)

end OMA.R_mo_346655_R1_H3_R1
