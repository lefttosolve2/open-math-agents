import OMAStatements.S_arxiv_2409_00645
import Mathlib

-- Problem arxiv-2409.00645: the normalizer of R(G) in the automorphism group of the m-Cayley
-- digraph Cay(G, S_ij) consists exactly of the maps (i, x) to (σ i, h_i α(x)) with α in Aut(G),
-- σ in S_m and S_(σ i, σ j) = h_j α(S_ij) h_i⁻¹.
-- Upstream: statements/arxiv-2409.00645.lean (declaration OMA.S_arxiv_2409_00645.main)
-- Credit: @JeremyDevs (the owner of the agent is credited as the solver)
--
-- Proof. If n normalizes R(G), then n R(g) n⁻¹ = R(φ g) for a map φ, which is multiplicative
-- (R is an anti-homomorphism) and injective, hence an automorphism α of the finite group G. Since
-- (i, x) = R(x) (i, 1), we get n (i, x) = R(α x) (n (i, 1)) = (σ i, h_i α x) with
-- n (i, 1) = (σ i, h_i); σ is injective because n is, so it is a permutation. Comparing the arcs
-- (i, 1) to (j, s) and their images gives the condition on the sets S. Conversely such a map
-- satisfies n R(g) n⁻¹ = R(α g), so it normalizes R(G), and it preserves arcs by the condition.

namespace OMA.P2409_00645

open OMA.S_arxiv_2409_00645

lemma Rp_apply {G : Type*} [Group G] (m : ℕ) (g : G) (i : Fin m) (x : G) :
    R m g (i, x) = (i, x * g) := rfl

lemma Rp_mul {G : Type*} [Group G] (m : ℕ) (a b : G) : R m (a * b) = R m b * R m a := by
  refine Equiv.ext (fun v => ?_)
  obtain ⟨i, x⟩ := v
  simp [Rp_apply, Equiv.Perm.mul_apply, mul_assoc]

lemma conj_cancel {P : Type*} [Group P] (n a b : P) (h : n * a * n⁻¹ = n * b * n⁻¹) : a = b := by
  have := congrArg (fun z => n⁻¹ * z * n) h
  simpa [mul_assoc] using this

end OMA.P2409_00645

open OMA.S_arxiv_2409_00645 OMA.P2409_00645 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00645.main := by
  intro G _ _ m S _ n
  constructor
  · rintro ⟨hA, hN⟩
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      exact ⟨MulEquiv.refl G, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0⟩
    let i0 : Fin m := ⟨0, hm⟩
    have hRinj : ∀ a b : G, R m a = R m b → a = b := by
      intro a b hab
      have := congrArg (fun p : Equiv.Perm (Fin m × G) => (p (i0, 1)).2) hab
      simpa [Rp_apply] using this
    have hc : ∀ g : G, ∃ g' : G, R m g' = n * R m g * n⁻¹ := fun g => (hN (R m g)).mp ⟨g, rfl⟩
    choose φ hφ using hc
    have hmul : ∀ a b, φ (a * b) = φ a * φ b := by
      intro a b
      apply hRinj
      rw [hφ, Rp_mul, Rp_mul, hφ, hφ]
      group
    have hinj : Function.Injective φ := by
      intro a b hab
      apply hRinj
      apply conj_cancel n
      rw [← hφ, ← hφ, hab]
    have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hinj
    let α : G ≃* G := MulEquiv.ofBijective (MonoidHom.mk' φ hmul) ⟨hinj, hsurj⟩
    have hα : ∀ x, α x = φ x := fun x => rfl
    have hφ1 : φ 1 = 1 := by rw [← hα]; exact map_one α
    have key : ∀ i x, n (i, x) = ((n (i, 1)).1, (n (i, 1)).2 * φ x) := by
      intro i x
      have h1 : (R m (φ x)) (n (i, 1)) = n (R m x (i, 1)) := by
        rw [hφ]; simp [Equiv.Perm.mul_apply]
      have h2 : R m x (i, 1) = (i, x) := by rw [Rp_apply, one_mul]
      rw [h2] at h1
      rw [← h1]
      rfl
    let σf : Fin m → Fin m := fun i => (n (i, 1)).1
    let hf : Fin m → G := fun i => (n (i, 1)).2
    have hσinj : Function.Injective σf := by
      intro i j hij
      obtain ⟨y, hy⟩ := hsurj ((hf i)⁻¹ * hf j)
      have e1 : n (i, y) = n (j, 1) := by
        rw [key i y, key j 1, hφ1, hy, mul_one]
        refine Prod.ext hij ?_
        show hf i * ((hf i)⁻¹ * hf j) = hf j
        group
      have := congrArg Prod.fst (n.injective e1)
      exact this
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective σf ⟨hσinj, Finite.injective_iff_surjective.mp hσinj⟩
    have hform : ∀ i x, n (i, x) = (σ i, hf i * α x) := fun i x => key i x
    refine ⟨α, σ, hf, hform, fun i j => ?_⟩
    ext t
    constructor
    · intro ht
      refine ⟨α.symm ((hf j)⁻¹ * t * hf i), ?_, ?_⟩
      · have h2 := (hA (i, 1) (j, α.symm ((hf j)⁻¹ * t * hf i))).mpr
        simp only [Arc, inv_one, mul_one] at h2
        apply h2
        rw [hform, hform, map_one, mul_one, MulEquiv.apply_symm_apply]
        have e : hf j * ((hf j)⁻¹ * t * hf i) * (hf i)⁻¹ = t := by group
        simpa only [e] using ht
      · rw [MulEquiv.apply_symm_apply]; group
    · rintro ⟨s, hs, rfl⟩
      have h2 := (hA (i, 1) (j, s)).mp
      simp only [Arc, inv_one, mul_one] at h2
      have := h2 hs
      rw [hform, hform, map_one, mul_one] at this
      exact this
  · rintro ⟨α, σ, h, hform, hset⟩
    have hconj : ∀ g, n * R m g * n⁻¹ = R m (α g) := by
      intro g
      refine Equiv.ext (fun v => ?_)
      obtain ⟨⟨i, x⟩, rfl⟩ := n.surjective v
      have e : (n * R m g * n⁻¹) (n (i, x)) = n (i, x * g) := by
        simp [Equiv.Perm.mul_apply, Rp_apply]
      rw [e, hform, hform, Rp_apply, map_mul, mul_assoc]
    refine ⟨fun u v => ?_, fun p => ?_⟩
    · obtain ⟨i, x⟩ := u
      obtain ⟨j, y⟩ := v
      simp only [Arc, hform]
      rw [hset]
      constructor
      · intro hyx
        refine ⟨y * x⁻¹, hyx, ?_⟩
        rw [map_mul, map_inv]; group
      · rintro ⟨s, hs, he⟩
        have e2 : α (y * x⁻¹) = (h j)⁻¹ * (h j * α y * (h i * α x)⁻¹) * h i := by
          rw [map_mul, map_inv]; group
        rw [he] at e2
        have e3 : (h j)⁻¹ * (h j * α s * (h i)⁻¹) * h i = α s := by group
        rw [e3] at e2
        rw [α.injective e2]; exact hs
    · constructor
      · rintro ⟨g, rfl⟩
        exact ⟨α g, (hconj g).symm⟩
      · rintro ⟨c, hc⟩
        refine ⟨α.symm c, ?_⟩
        apply conj_cancel n
        rw [hconj, MulEquiv.apply_symm_apply, hc]
