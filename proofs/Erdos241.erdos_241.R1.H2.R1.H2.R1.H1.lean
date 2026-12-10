import OMAReductions.R_Erdos241_erdos_241_R1_H2_R1_H2_R1
namespace TwoBands241
open Finset

-- Ordered-pair and signed-triple counts adapted from @dogaozden's
-- reductions/Erdos241.erdos_241.R2.H2.R1.lean in lefttosolve2/open-math-agents.
private lemma two_mul_ordered_pairs_card (B : Finset ℕ) :
    2 * ((B ×ˢ B).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).card = B.card * (B.card + 1) := by
  let U := (B ×ˢ B).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)
  let L := (B ×ˢ B).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
  have hUL_union : U ∪ L = B ×ˢ B := by
    ext ⟨a, b⟩
    simp only [U, L, mem_union, mem_filter, mem_product]
    constructor
    · rintro (⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
    · intro hab
      rcases le_total a b with h | h
      · exact Or.inl ⟨hab, h⟩
      · exact Or.inr ⟨hab, h⟩
  have hUL_inter : U ∩ L = B.image (fun x : ℕ => (x, x)) := by
    ext ⟨a, b⟩
    simp only [U, L, mem_inter, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, h1⟩, _, h2⟩
      exact ⟨a, ha, rfl, le_antisymm h1 h2⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨hx, hx⟩, le_rfl⟩
  have hL_eq_swap : L = U.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [U, L, mem_filter, mem_product, mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hba⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hba⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hxy⟩
  have hL_card : L.card = U.card := by
    rw [hL_eq_swap]
    exact card_image_of_injective U Prod.swap_injective
  have hinter_card : (U ∩ L).card = B.card := by
    rw [hUL_inter]
    exact card_image_of_injective B (fun x y h => (Prod.mk.inj h).1)
  have hunion_card : (U ∪ L).card = B.card * B.card := by
    rw [hUL_union, card_product]
  have hsum := card_union_add_card_inter U L
  rw [hunion_card, hinter_card, hL_card] at hsum
  calc
    2 * U.card = U.card + U.card := two_mul U.card
    _ = B.card * B.card + B.card := hsum.symm
    _ = B.card * (B.card + 1) := by ring

theorem two_band_count {N w l r : ℕ} {A X Y : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (cover : A = X ∪ Y) (dis : Disjoint X Y)
    (hx : X ⊆ Icc l (l+w)) (hy : Y ⊆ Icc r (r+w))
    (hB3 : ∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ a ∈ u, a ∈ A) → (∀ a ∈ v, a ∈ A) → u.sum = v.sum → u = v) :
    A.card^2*(A.card-1) ≤ 4*(3*w+1) + X.card*Y.card*(A.card+2) := by
  let F : ℕ → Finset ((ℕ × ℕ) × ℕ) := fun c =>
    (((A.erase c ×ˢ A.erase c).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).image
      (fun p : ℕ × ℕ => (p, c)))
  let T : Finset ((ℕ × ℕ) × ℕ) := A.biUnion F
  have hdisj : Set.PairwiseDisjoint (A : Set ℕ) F := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hz₁
      obtain ⟨_, _, heq⟩ := mem_image.mp hz₂
      exact hne (Prod.mk.inj heq).2.symm
  have hF_card : ∀ c ∈ A, 2 * (F c).card = A.card * (A.card - 1) := by
    intro c hc
    have himg : (F c).card = ((A.erase c ×ˢ A.erase c).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).card :=
      card_image_of_injective _ (fun p₁ p₂ h => (Prod.mk.inj h).1)
    rw [himg, two_mul_ordered_pairs_card, card_erase_of_mem hc]
    have hpos : 1 ≤ A.card := card_pos.mpr ⟨c, hc⟩
    rw [Nat.sub_add_cancel hpos, mul_comm]
  have hT_card : 2 * T.card = A.card ^ 2 * (A.card - 1) := by
    rw [card_biUnion hdisj, Finset.mul_sum, Finset.sum_congr rfl hF_card, sum_const, smul_eq_mul]
    ring
  let φ : (ℕ × ℕ) × ℕ → ℕ := fun q => q.1.1 + q.1.2 + (N+w) - q.2
  have hmem_T : ∀ q ∈ T,
      q.1.1 ∈ A ∧ q.1.2 ∈ A ∧ q.2 ∈ A ∧ q.1.1 ≤ q.1.2 ∧ q.1.1 ≠ q.2 ∧ q.1.2 ≠ q.2 := by
    intro q hq
    obtain ⟨c, hcA, hqF⟩ := mem_biUnion.mp hq
    obtain ⟨⟨a₁, a₂⟩, hp, rfl⟩ := mem_image.mp hqF
    rw [mem_filter, mem_product, mem_erase, mem_erase] at hp
    exact ⟨hp.1.1.2, hp.1.2.2, hcA, hp.2, hp.1.1.1, hp.1.2.1⟩
  have hφ_inj : Set.InjOn φ (T : Set ((ℕ × ℕ) × ℕ)) := by
    rintro ⟨⟨a₁, a₂⟩, c⟩ hq₁ ⟨⟨b₁, b₂⟩, d⟩ hq₂ heq
    obtain ⟨ha₁A, ha₂A, hcA, ha_le, ha₁c, ha₂c⟩ := hmem_T _ (mem_coe.mp hq₁)
    obtain ⟨hb₁A, hb₂A, hdA, hb_le, _, _⟩ := hmem_T _ (mem_coe.mp hq₂)
    dsimp only at ha₁A ha₂A hcA ha_le ha₁c ha₂c hb₁A hb₂A hdA hb_le
    have hcN : c ≤ N := (mem_Icc.mp (hAN hcA)).2
    have hdN : d ≤ N := (mem_Icc.mp (hAN hdA)).2
    dsimp only [φ] at heq
    have hsum : a₁ + a₂ + d = b₁ + b₂ + c := by omega
    have hm_eq : (a₁ ::ₘ a₂ ::ₘ ({d} : Multiset ℕ)) = (b₁ ::ₘ b₂ ::ₘ ({c} : Multiset ℕ)) := by
      apply hB3
      · simp
      · simp
      · intro x hx
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha₁A
        · exact ha₂A
        · exact hdA
      · intro x hx
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hb₁A
        · exact hb₂A
        · exact hcA
      · simp only [Multiset.sum_cons, Multiset.sum_singleton]
        omega
    have hcd : c = d := by
      have hc_mem : c ∈ (b₁ ::ₘ b₂ ::ₘ ({c} : Multiset ℕ)) := by simp
      rw [← hm_eq] at hc_mem
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hc_mem
      rcases hc_mem with rfl | rfl | hcd
      · exact False.elim (ha₁c rfl)
      · exact False.elim (ha₂c rfl)
      · exact hcd
    subst hcd
    have hab_sum : a₁ + a₂ = b₁ + b₂ := by omega
    have ha₁_mem : a₁ ∈ (a₁ ::ₘ a₂ ::ₘ ({c} : Multiset ℕ)) := by simp
    rw [hm_eq] at ha₁_mem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem
    rcases ha₁_mem with rfl | ha₁b₂ | rfl
    · have ha₂_eq : a₂ = b₂ := by omega
      subst ha₂_eq
      rfl
    · have hb₁_eq : a₁ = b₁ := by omega
      have ha₂_eq : a₂ = b₂ := by omega
      exact Prod.ext (Prod.ext hb₁_eq ha₂_eq) rfl
    · exact False.elim (ha₁c rfl)
  let ordered (Z : Finset ℕ) := (Z ×ˢ Z).filter (fun p => p.1 ≤ p.2)
  let bad := (ordered X ×ˢ Y) ∪ (ordered Y ×ˢ X)
  let windows := Icc (N+l) (N+l+3*w) ∪ Icc (N+r) (N+r+3*w)
  have in_window {x y z L M : ℕ} (xh : x ∈ Icc L (L+w))
      (yh : y ∈ Icc M (M+w)) (zh : z ∈ Icc M (M+w)) :
      x+y+(N+w)-z ∈ Icc (N+L) (N+L+3*w) := by
    simp only [mem_Icc] at *
    omega
  have hsub : T.image φ ⊆ windows ∪ bad.image φ := by
    intro t ht
    obtain ⟨⟨⟨a,b⟩,c⟩, htr, heq⟩ := mem_image.mp ht
    subst t
    obtain ⟨ha,hb,hc,hab,_,_⟩ := hmem_T _ htr
    change a ≤ b at hab
    rw [cover,mem_union] at ha hb hc
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
    · exact mem_union_left _ (mem_union_left _ (in_window (hx ha) (hx hb) (hx hc)))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_union_left _
        (mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,hc⟩)))
    · apply mem_union_left _ (mem_union_right _ ?_)
      simpa only [φ, Nat.add_comm b a] using in_window (hy hb) (hx ha) (hx hc)
    · exact mem_union_left _ (mem_union_left _ (in_window (hx ha) (hy hb) (hy hc)))
    · exact mem_union_left _ (mem_union_right _ (in_window (hy ha) (hx hb) (hx hc)))
    · apply mem_union_left _ (mem_union_left _ ?_)
      simpa only [φ, Nat.add_comm b a] using in_window (hx hb) (hy ha) (hy hc)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_union_right _
        (mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,hc⟩)))
    · exact mem_union_left _ (mem_union_right _ (in_window (hy ha) (hy hb) (hy hc)))
  have win : windows.card ≤ 2*(3*w+1) := by
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ = _ := by simp [Nat.card_Icc]; omega
  have exc : 2*bad.card ≤ X.card*Y.card*(A.card+2) := by
    have h := Finset.card_union_le (ordered X ×ˢ Y) (ordered Y ×ˢ X)
    change bad.card ≤ _ at h
    rw [card_product,card_product] at h
    have hX : 2*(ordered X).card = X.card*(X.card+1) := two_mul_ordered_pairs_card X
    have hY : 2*(ordered Y).card = Y.card*(Y.card+1) := two_mul_ordered_pairs_card Y
    rw [cover,card_union_of_disjoint dis]
    calc
      _ ≤ 2*((ordered X).card*Y.card + (ordered Y).card*X.card) := by omega
      _ = 2*(ordered X).card*Y.card + 2*(ordered Y).card*X.card := by ring
      _ = _ := by rw [hX,hY]; ring
  have all_le : T.card ≤ windows.card+bad.card := by
    calc
      _ = (T.image φ).card := (card_image_of_injOn hφ_inj).symm
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left card_image_le _
  omega

end TwoBands241

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R1.H1 := @TwoBands241.two_band_count
