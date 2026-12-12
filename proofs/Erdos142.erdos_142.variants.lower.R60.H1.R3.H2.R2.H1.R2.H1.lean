import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R2

-- Credit: @NathanNT
open Finset

-- Keep the offsets positive by adding the coordinate bounds before subtracting.
private lemma translate_grid {W : Type} (U : Finset W) (G : Finset (ℕ × ℕ))
    (X Y : ℕ) (hx : 0 < X) (hy : 0 < Y)
    (box : G ⊆ (Icc 1 X).product (Icc 1 Y))
    (f g : W → ℕ) (hf : ∀ w ∈ U, f w ≤ X) (hg : ∀ w ∈ U, g w ≤ Y) :
    ∃ (A : Finset W) (c e : ℕ), G.card * U.card ≤ (2 * X) * (2 * Y) * A.card ∧
      ∀ w ∈ A, ∃ p ∈ G, p.1 + X = c + f w ∧ p.2 + Y = e + g w := by
  classical
  let D := G ×ˢ U
  let B := Icc 1 (2 * X) ×ˢ Icc 1 (2 * Y)
  let d := fun z : (ℕ × ℕ) × W => (z.1.1 + X - f z.2, z.1.2 + Y - g z.2)
  have hB : B.Nonempty := ⟨(1, 1), by simp [B]; omega⟩
  have maps : (D : Set ((ℕ × ℕ) × W)).MapsTo d B := by
    intro z hz
    obtain ⟨hp, hw⟩ := mem_product.mp hz
    obtain ⟨hx', hy'⟩ := mem_product.mp (box hp)
    obtain ⟨a,b⟩ := mem_Icc.mp hx'
    obtain ⟨u,v⟩ := mem_Icc.mp hy'
    have := hf z.2 hw
    have := hg z.2 hw
    exact mem_product.mpr ⟨mem_Icc.mpr (by dsimp [d]; omega), mem_Icc.mpr (by dsimp [d]; omega)⟩
  let F := fun t => D.filter fun z => d z = t
  obtain ⟨t, _, ht⟩ := exists_max_image B (fun t => (F t).card) hB
  have key (z) (hz : z ∈ F t) :
      z.1.1 + X = t.1 + f z.2 ∧ z.1.2 + Y = t.2 + g z.2 := by
    obtain ⟨hd, rfl⟩ := mem_filter.mp hz
    have hw := (mem_product.mp hd).2
    have := hf z.2 hw
    have := hg z.2 hw
    dsimp [d]
    omega
  have inj : Set.InjOn Prod.snd (F t : Set ((ℕ × ℕ) × W)) := by
    rintro ⟨⟨a,b⟩,w⟩ hz ⟨⟨c,e⟩,v⟩ hv (rfl : w = v)
    have h := key _ hz
    have h' := key _ hv
    dsimp at h h'
    exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) rfl
  refine ⟨(F t).image Prod.snd, t.1, t.2, ?_, ?_⟩
  · rw [card_image_of_injOn inj]
    calc
      G.card * U.card = D.card := (card_product G U).symm
      _ = ∑ s ∈ B, (F s).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _s ∈ B, (F t).card := sum_le_sum ht
      _ = _ := by simp [B, Nat.card_Icc]
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    exact ⟨z.1, (mem_product.mp (mem_filter.mp hz).1).1, key z hz⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R2.H1 := by
  intro k N hk hN G hG
  let f := fun w : Fin N → Fin k => ∑ j, ((w j).val - 1)
  let g := fun w : Fin N → Fin k => ∑ j, (if (w j).val = 0 then 0 else 1 : ℕ)
  have hf (w) (_ : w ∈ univ) : f w ≤ k * N := calc
    _ ≤ ∑ _j : Fin N, k := sum_le_sum fun j _ => (Nat.sub_le _ _).trans (w j).isLt.le
    _ = _ := by simp [mul_comm]
  have hg (w) (_ : w ∈ univ) : g w ≤ N := calc
    _ ≤ ∑ _j : Fin N, (1 : ℕ) := sum_le_sum fun j _ => by split <;> simp
    _ = _ := by simp
  obtain ⟨A,c,e,h,hp⟩ := translate_grid univ G (k*N) N (by positivity) hN hG f g hf hg
  refine ⟨A,k*N,N,c,e,?_,hp⟩
  rw [show 4*k*N^2 = 2*(k*N)*(2*N) by ring]
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using h
