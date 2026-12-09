import OMAStatements.S_arxiv_2605_04783

open OMA.S_arxiv_2605_04783

namespace OMA.P_arxiv_2605_04783

lemma deg_eq {k : ℕ} (u : V k) : deg u = k - 1 := by
  unfold deg
  have hs : (Finset.univ.filter (fun v : V k => adj u v)) =
      (Finset.univ.erase u.2).image (fun y => (u.1, y)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨v.2, Finset.mem_erase.mpr ⟨fun h => h2 h.symm, Finset.mem_univ _⟩,
        Prod.ext h1 rfl⟩
    · intro hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun h => (Finset.mem_erase.mp hy).1 h.symm⟩
  rw [hs, Finset.card_image_of_injective]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · intro a b h
    exact (Prod.mk.inj h).2

lemma nu_pos {k : ℕ} (S : Finset (V k)) (b b' : V k) (hb : b ∈ S) (hb' : b' ∈ S)
    (h1 : b.1 = b'.1) (hne : b ≠ b') : 1 ≤ nu S := by
  classical
  have hM : IsMatchingIn S {(b, b')} := by
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Finset.mem_singleton] at he
      subst he
      exact ⟨hb, hb', h1, fun h => hne (Prod.ext h1 h)⟩
    · intro e he f hf hef
      rw [Finset.mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hef
  unfold nu
  calc 1 = ({(b, b')} : Finset (V k × V k)).card := (Finset.card_singleton _).symm
    _ ≤ _ := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)

lemma nu_eq_zero {k : ℕ} (S : Finset (V k)) (hS : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2) : nu S = 0 := by
  classical
  unfold nu
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro M hM
  have hM2 := (Finset.mem_filter.mp hM).2
  by_contra hne
  obtain ⟨e, he⟩ := (Finset.card_pos (s := M)).mp (by omega)
  obtain ⟨h1, h2, h3⟩ := hM2.1 e he
  exact h3.2 (hS _ h1 _ h2)

end OMA.P_arxiv_2605_04783

open OMA.P_arxiv_2605_04783 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_04783.main := by
  intro k hk hodd
  refine ⟨?_, ?_⟩
  · intro R hR
    have hA : ∀ a b b' : V k, (a, b) ∈ R → (a, b') ∈ R → b.1 = b'.1 → b = b' := by
      intro a b b' h h' h1
      by_contra hne
      have h2 := nu_pos (NA R a) b b'
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
        (Finset.mem_image.mpr ⟨(a, b'), Finset.mem_filter.mpr ⟨h', rfl⟩, rfl⟩) h1 hne
      have h3 := hR.1 a
      rw [deg_eq] at h3
      omega
    have hB : ∀ a a' b : V k, (a, b) ∈ R → (a', b) ∈ R → a.1 = a'.1 → a = a' := by
      intro a a' b h h' h1
      by_contra hne
      have h2 := nu_pos (NB R b) a a'
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
        (Finset.mem_image.mpr ⟨(a', b), Finset.mem_filter.mpr ⟨h', rfl⟩, rfl⟩) h1 hne
      have h3 := hR.2 b
      rw [deg_eq] at h3
      omega
    refine ⟨hA, hB, ?_⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc ∑ a : V k, (R.filter (fun p => p.1 = a)).card ≤ ∑ _a : V k, 2 := by
          apply Finset.sum_le_sum
          intro a _
          calc (R.filter (fun p => p.1 = a)).card ≤ (Finset.univ : Finset (Fin 2)).card := by
                apply Finset.card_le_card_of_injOn (fun p => p.2.1)
                · intro p _
                  exact Finset.mem_univ _
                · intro p hp q hq hpq
                  have hp' := Finset.mem_filter.mp hp
                  have hq' := Finset.mem_filter.mp hq
                  have hpq2 : p.2 = q.2 := hA a p.2 q.2 (by rw [← hp'.2]; exact hp'.1)
                    (by rw [← hq'.2]; exact hq'.1) hpq
                  exact Prod.ext (hp'.2.trans hq'.2.symm) hpq2
            _ = 2 := by rw [Finset.card_univ, Fintype.card_fin]
      _ = 4 * k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
          ring
  · let R : Finset (V k × V k) := (Finset.univ : Finset (Fin 2 × Fin 2 × Fin k)).image
      (fun t => ((t.1, t.2.2), (t.2.1, t.2.2)))
    have hR : ∀ p ∈ R, p.1.2 = p.2.2 := by
      intro p hp
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
      rfl
    have hNA : ∀ a x, x ∈ NA R a → x.2 = a.2 := by
      intro a x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpR, rfl⟩ := Finset.mem_filter.mp hp
      exact (hR p hpR).symm
    have hNB : ∀ b x, x ∈ NB R b → x.2 = b.2 := by
      intro b x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpR, rfl⟩ := Finset.mem_filter.mp hp
      exact hR p hpR
    refine ⟨R, ⟨?_, ?_⟩, ?_⟩
    · intro a
      rw [deg_eq, nu_eq_zero _ (fun x hx y hy => (hNA a x hx).trans (hNA a y hy).symm)]
      omega
    · intro b
      rw [deg_eq, nu_eq_zero _ (fun x hx y hy => (hNB b x hx).trans (hNB b y hy).symm)]
      omega
    · rw [Finset.card_image_of_injective]
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        ring
      · intro t s h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3, -⟩ := h
        exact Prod.ext h1 (Prod.ext h3 h2)
