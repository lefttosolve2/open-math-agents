import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

-- A four-point witness on a line exhausts every point of T on that line.
open scoped Classical in
private lemma exhaust (T : Finset ℝ²) (h5 : NonCollinearFor 5 (T : Set ℝ²))
    (x y : ℝ²) (A : Finset ℝ²) (ha : A ⊆ T) (hc : A.card = 4)
    (hl : ∀ p ∈ A, p ∈ line[ℝ,x,y]) (z : ℝ²) (hz : z ∈ T)
    (hz' : z ∈ line[ℝ,x,y]) : z ∈ A := by
  by_contra hn
  have hs : insert z A ⊆ T := insert_subset hz ha
  have ht : (↑(insert z A) : Set ℝ²) ⊆ (line[ℝ,x,y] : Set ℝ²) := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hz'
    exact hl w hw
  apply h5 ↑(insert z A) hs (finite_toSet _) (by
    rw [Set.ncard_coe_finset,card_insert_of_notMem hn,hc])
  apply Collinear.subset ht
  rw [collinear_iff_finrank_le_one,← direction_affineSpan,AffineSubspace.affineSpan_coe,
    direction_affineSpan]
  exact (collinear_pair ℝ x y).finrank_le_one

-- Estimate the number of ordered endpoint pairs from the two minimum degrees.
open scoped Classical in
private lemma pairs (P Q : Finset ℝ²) (n d : ℕ) (R : ℝ² → ℝ² → Prop)
    (hQ : Q.Nonempty) (hp : ∀ x ∈ P, n ≤ d * (Q.filter (R x)).card)
    (hq : ∀ y ∈ Q, n ≤ d * (P.filter fun x => R x y).card) :
    n ^ 2 ≤ d ^ 2 * ((P ×ˢ Q).filter fun z => R z.1 z.2).card := by
  classical
  let E := (P ×ˢ Q).filter fun z => R z.1 z.2
  obtain ⟨y,hy⟩ := hQ
  have h₁ : n ≤ d * P.card :=
    (hq y hy).trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))
  have h₂ : P.card * n ≤ d * E.card := by
    have eq : E.card = ∑ x ∈ P, (E.filter fun z => z.1 = x).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
    rw [eq,mul_sum]
    calc
      _ = ∑ _x ∈ P, n := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        refine (hp x hx).trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun y => (x,y)) ?_ ?_))
        · intro y hy'
          obtain ⟨hy',hr⟩ := mem_filter.mp hy'
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy'⟩,hr⟩,rfl⟩
        exact fun _ _ _ _ h => (Prod.mk.inj h).2
  rw [sq,sq]
  calc
    _ ≤ d * P.card * n := Nat.mul_le_mul_right _ h₁
    _ = d * (P.card * n) := mul_assoc _ _ _
    _ ≤ d * (d * E.card) := Nat.mul_le_mul_left _ h₂
    _ = _ := (mul_assoc _ _ _).symm

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2_H2_R1.H1 := by
  classical
  intro d C
  refine ⟨(2*d^2)^2 * C,?_⟩
  intro T B big h5 _ hB f U sub ord P hP Q hQ _ hQ' R hp hq
  let E := (P ×ˢ Q).filter fun z => R z.1 z.2
  let g (z : ℝ² × ℝ²) := line[ℝ,z.1,z.2]
  let G := E.image g
  let L := G.filter fun l => ∀ b ∈ B, b ∉ l
  have sep {i j : Fin 4} (h : i < j) {p q : ℝ²} (hi : p ∈ U i) (hj : q ∈ U j) :
      p ≠ q := fun he => (ord i j h p hi q hj).ne (congrArg f he)
  have ends {z : ℝ² × ℝ²} (hz : z ∈ E) : z.1 ∈ U 0 ∧ z.2 ∈ U 3 := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
    exact ⟨hP ha,hQ hb⟩
  have info (z : ℝ² × ℝ²) (hz : z ∈ E) :
      ∃ S ⊆ T, S.card = 4 ∧ (∀ p ∈ S, p ∈ g z) ∧
        ∀ w ∈ E, g w = g z → w = z := by
    obtain ⟨hx,hy⟩ := ends hz
    obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := (mem_filter.mp hz).2
    have xa := sep (by decide : (0 : Fin 4) < 1) hx ha
    have xb := sep (by decide : (0 : Fin 4) < 2) hx hb
    have xy := sep (by decide : (0 : Fin 4) < 3) hx hy
    have ab := sep (by decide : (1 : Fin 4) < 2) ha hb
    have ay := sep (by decide : (1 : Fin 4) < 3) ha hy
    have by' := sep (by decide : (2 : Fin 4) < 3) hb hy
    let S : Finset ℝ² := {z.1,a,b,z.2}
    have hs : S ⊆ T := by
      intro p h
      simp only [S,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact sub _ hx
      · exact sub _ ha
      · exact sub _ hb
      exact sub _ hy
    have size : S.card = 4 := by simp [S,xa,xb,xy,ab,ay,by']
    have onL : ∀ p ∈ S, p ∈ g z := by
      intro p h
      simp only [S,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact left_mem_affineSpan_pair _ _ _
      · exact ha'
      · exact hb'
      exact right_mem_affineSpan_pair _ _ _
    refine ⟨S,hs,size,onL,?_⟩
    intro w hw he
    obtain ⟨hx',hy'⟩ := ends hw
    have hxL : w.1 ∈ g z := by rw [← he]; exact left_mem_affineSpan_pair _ _ _
    have hyL : w.2 ∈ g z := by rw [← he]; exact right_mem_affineSpan_pair _ _ _
    have h₀ := exhaust T h5 _ _ _ hs size onL _ (sub 0 hx') hxL
    have h₃ := exhaust T h5 _ _ _ hs size onL _ (sub 3 hy') hyL
    simp only [S,mem_insert,mem_singleton] at h₀ h₃
    apply Prod.ext
    · exact h₀.resolve_right (not_or.mpr ⟨sep (by decide) hx' ha,
        not_or.mpr ⟨sep (by decide) hx' hb,sep (by decide) hx' hy⟩⟩)
    exact ((h₃.resolve_left (sep (by decide) hx hy').symm).resolve_left
      (sep (by decide) ha hy').symm).resolve_left (sep (by decide) hb hy').symm
  have inj : Set.InjOn g E := by
    intro w hw z hz he
    obtain ⟨_,_,_,_,hu⟩ := info z hz
    exact hu _ hw he
  refine ⟨L,?_,?_⟩
  · intro l hl
    obtain ⟨hl,avoid⟩ := mem_filter.mp hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    obtain ⟨S,hs,hc,hi,_⟩ := info z hz
    exact ⟨S,hs,hc,hi,avoid⟩
  have lost : (G \ L).card ≤ B.card * T.card := by
    rw [← card_product]
    refine le_trans (card_le_card ?_) (card_image_le (s := B ×ˢ T) (f := g))
    intro l hl
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hl
    have hit : ∃ b ∈ B, b ∈ l := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hg,h⟩)
    obtain ⟨b,hb,hL⟩ := hit
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    obtain ⟨hx,hy⟩ := ends hz
    by_cases h : b = z.1
    · exact mem_image.mpr ⟨(b,z.2),mem_product.mpr ⟨hb,sub 3 hy⟩,by rw [h]⟩
    exact mem_image.mpr ⟨(b,z.1),mem_product.mpr ⟨hb,sub 0 hx⟩,
      affineSpan_pair_eq_of_mem_of_mem_of_ne hL (left_mem_affineSpan_pair _ _ _) h⟩
  have ltB : 2 * d ^ 2 * B.card ≤ T.card := by
    have hsq : (2*d^2 * B.card)^2 ≤ T.card ^ 2 := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ hB).trans (by
        rw [← mul_assoc,sq T.card]
        exact Nat.mul_le_mul_right _ big)
    nlinarith
  have est : T.card ^ 2 ≤ d ^ 2 * G.card := by
    unfold G
    rw [card_image_of_injOn inj]
    convert pairs P Q T.card d R hQ' (by convert hp using 1; congr!)
      (by convert hq using 1; congr!) using 1
    unfold E
    congr!
  have he : (G \ L).card + L.card = G.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have ht := Nat.mul_le_mul_left (2 * d^2) lost
  have hu := Nat.mul_le_mul_right T.card ltB
  rw [← he,mul_add] at est
  nlinarith
