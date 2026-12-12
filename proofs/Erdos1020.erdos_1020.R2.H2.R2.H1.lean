import OMAReductions.R_Erdos1020_erdos_1020_R2_H2_R2

-- Credit: @jaredsaintaubin
/-!
# Uniform stability for the star bound

A strict violation forces positive escape density outside every set of
s centers, with an absolute threshold independent of both parameters.

We first establish the disjointness estimates and the earlier bound on
missing singleton links. Positive association and the degree-two remainder
give a rank-independent dense matching theorem. Choosing a fixed set of
good centers then reduces the problem to successive deletions that retain
a dense collection of common links.

The ambient shifting and packing results are from @aptimass's R2 reduction,
which credits @Mapika for the permutation counting. The shifting step near
the end refines R2 by tracking escapes during each compression.
-/

namespace Erdos1020.CompletedResiduals.Kneser

open Finset

/-- The unnormalized disjoint-set operator takes a containment indicator
to a constant multiple of an avoidance indicator. -/
theorem neighbors_containing {α : Type*} [DecidableEq α]
    (B X T : Finset α) (r : ℕ) (inside : X ⊆ B) (test : T ⊆ B) (small : T.card ≤ r) :
    (((B \ X).powersetCard r).filter (T ⊆ ·)).card =
      if Disjoint T X then (B.card-X.card-T.card).choose (r-T.card) else 0 := by
  classical
  by_cases dis : Disjoint T X
  · rw [if_pos dis]
    have sub : T ⊆ B \ X := fun x hx => mem_sdiff.mpr ⟨test hx,fun h => disjoint_left.mp dis hx h⟩
    rw [card_filter_powersetCard_subset T _ r sub small, card_sdiff_of_subset inside]
  · rw [if_neg dis,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro Y hy
    obtain ⟨hY,hT⟩ := mem_filter.mp hy
    exact dis (disjoint_left.mpr fun x hx hX =>
      (mem_sdiff.mp ((mem_powersetCard.mp hY).1 (hT hx))).2 hX)

/-- Inclusion-exclusion expands an avoidance indicator in containment indicators. -/
theorem avoidance {α R : Type*} [DecidableEq α] [CommRing R] (T X : Finset α) :
    (if Disjoint T X then (1:R) else 0) =
      ∑ D ∈ T.powerset, if D ⊆ X then (-1 : R)^D.card else 0 := by
  classical
  have keep : T.powerset.filter (· ⊆ X) = (T ∩ X).powerset := by
    ext D
    simp only [mem_filter,mem_powerset,Finset.subset_inter_iff]
  rw [← sum_filter,keep]
  by_cases h : Disjoint T X
  · simp [h,disjoint_iff_inter_eq_empty.mp h]
  · have ne : T ∩ X ≠ ∅ := fun e => h (disjoint_iff_inter_eq_empty.mpr e)
    rw [if_neg h]
    have expanded := Finset.prod_add (fun _ : α => (-1:R)) (fun _ => (1:R)) (T ∩ X)
    simpa [ne] using expanded

end Erdos1020.CompletedResiduals.Kneser

namespace Erdos1020.CliqueDeficit.ProductLayer

open Finset OMA.R_Erdos1020_erdos_1020_R2

/-- Each pair in a product layer has the same frequency under independent
permutations. Multiplication by the two binomial coefficients clears the denominator. -/
private theorem product_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (U : Finset α) (V : Finset β) (i j : ℕ)
    (hU : U.card = i) (hV : V.card = j) (F : Finset (Finset α × Finset β))
    (sized : ∀ E ∈ F, E.1.card = i ∧ E.2.card = j) :
    (∑ p : Equiv.Perm α × Equiv.Perm β,
      if (U.map p.1.toEmbedding, V.map p.2.toEmbedding) ∈ F then 1 else 0) *
        ((Fintype.card α).choose i * (Fintype.card β).choose j) =
      F.card * ((Fintype.card α).factorial * (Fintype.card β).factorial) := by
  classical
  let f (p : Equiv.Perm α × Equiv.Perm β) := (U.map p.1.toEmbedding, V.map p.2.toEmbedding)
  let hit := univ.filter (fun p => f p ∈ F)
  have byFiber := card_eq_sum_card_fiberwise (s := hit) (t := F) (f := f)
    (fun _ h => (mem_filter.mp h).2)
  change (∑ p, if f p ∈ F then 1 else 0) * _ = _
  rw [← card_filter]
  change hit.card * _ = _
  rw [byFiber, sum_mul]
  have each (E) (he : E ∈ F) :
      ((hit.filter (fun p => f p = E)).card *
        ((Fintype.card α).choose i * (Fintype.card β).choose j)) =
      (Fintype.card α).factorial * (Fintype.card β).factorial := by
    have split : hit.filter (fun p => f p = E) =
        (univ.filter (fun p : Equiv.Perm α => U.map p.toEmbedding = E.1)) ×ˢ
        (univ.filter (fun p : Equiv.Perm β => V.map p.toEmbedding = E.2)) := by
      ext p
      simp only [hit, mem_filter, mem_product, mem_univ, true_and]
      constructor
      · rintro ⟨_, eq⟩
        exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
      · rintro ⟨p1, p2⟩
        have eq : f p = E := Prod.ext p1 p2
        exact ⟨eq ▸ he, eq⟩
    rw [split, card_product, Nat.mul_mul_mul_comm, D_cnt_mul U E.1 i hU (sized _ he).1,
      D_cnt_mul V E.2 j hV (sized _ he).2]
  rw [sum_congr rfl each, sum_const, smul_eq_mul]

private theorem packing_average {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (i j h b : ℕ)
    (roomX : h*i ≤ Fintype.card α) (roomY : h*j ≤ Fintype.card β)
    (F : Finset (Finset α × Finset β)) (sized : ∀ E ∈ F, E.1.card = i ∧ E.2.card = j)
    (cap : ∀ (u : Fin h → Finset α) (v : Fin h → Finset β),
      (∀ k, (u k).card = i) → (∀ k, (v k).card = j) →
      (∀ k l, k ≠ l → Disjoint (u k) (u l)) → (∀ k l, k ≠ l → Disjoint (v k) (v l)) →
      (univ.filter (fun k => (u k, v k) ∈ F)).card ≤ b) :
    h * F.card ≤ b * ((Fintype.card α).choose i * (Fintype.card β).choose j) := by
  classical
  obtain ⟨U, us, ud⟩ := D_exists_blocks (α := α) h i roomX
  obtain ⟨V, vs, vd⟩ := D_exists_blocks (α := β) h j roomY
  let f (p : Equiv.Perm α × Equiv.Perm β) (k : Fin h) :=
    ((U k).map p.1.toEmbedding, (V k).map p.2.toEmbedding)
  let hit (p : Equiv.Perm α × Equiv.Perm β) := (univ.filter (fun k : Fin h => f p k ∈ F)).card
  have bound (p) : hit p ≤ b :=
    cap (fun k => (f p k).1) (fun k => (f p k).2)
      (fun k => (card_map _).trans (us _ k.isLt)) (fun k => (card_map _).trans (vs _ k.isLt))
      (fun k l ne => (disjoint_map _).mpr (ud _ k.isLt _ l.isLt (ne ∘ Fin.ext)))
      (fun k l ne => (disjoint_map _).mpr (vd _ k.isLt _ l.isLt (ne ∘ Fin.ext)))
  let W := (Fintype.card α).choose i * (Fintype.card β).choose j
  let N := (Fintype.card α).factorial * (Fintype.card β).factorial
  have total : (∑ p, hit p) * W = h * F.card * N := by
    simp only [hit, card_filter]
    rw [sum_comm, sum_mul]
    have each (k : Fin h) : (∑ p, if f p k ∈ F then 1 else 0) * W = F.card * N :=
      product_count (U k) (V k) i j (us _ k.isLt) (vs _ k.isLt) F sized
    rw [sum_congr rfl (fun k _ => each k), sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_assoc]
  have boundSum := sum_le_sum (s := (univ : Finset (Equiv.Perm α × Equiv.Perm β)))
    (fun p _ => bound p)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_perm, smul_eq_mul] at boundSum
  change _ ≤ N * b at boundSum
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N from Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  calc h * F.card * N = _ := total.symm
       _ ≤ (N*b)*W := Nat.mul_le_mul_right _ boundSum
       _ = _ := by change N * b * W = b * W * N; ring

/-- If `h` disjoint cells fit and at most `b` can belong to `F`, then `F`
occupies at most the fraction `b/h` of the product layer. Each side may
have rank zero as long as the entire edge is nonempty. -/
theorem packing_fraction {α : Type*} [DecidableEq α] (X Y : Finset α)
    (i j h b : ℕ) (apart : Disjoint X Y) (positive : 0 < i + j)
    (roomX : h*i ≤ X.card) (roomY : h*j ≤ Y.card) (F : Finset (Finset α))
    (sized : ∀ E ∈ F, E ⊆ X ∪ Y ∧ (E ∩ X).card = i ∧ (E ∩ Y).card = j)
    (free : ¬ F.HasHypergraphMatching (b+1)) :
    h * F.card ≤ b * (X.card.choose i * Y.card.choose j) := by
  classical
  let parts (E : Finset α) := (E.subtype (· ∈ X), E.subtype (· ∈ Y))
  let join (p : Finset X × Finset Y) : Finset α :=
    p.1.map (Function.Embedding.subtype _) ∪ p.2.map (Function.Embedding.subtype _)
  have recover (E) (sub : E ⊆ X ∪ Y) : join (parts E) = E := by
    ext x
    simp only [join, parts, subtype_map, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun he => (mem_union.mp (sub he)).elim (fun hx => Or.inl ⟨he, hx⟩) (fun hy => Or.inr ⟨he, hy⟩)⟩
  have cardParts (E Z : Finset α) : (E.subtype (· ∈ Z)).card = (E ∩ Z).card := by
    simpa only [card_map, filter_mem_eq_inter] using congrArg Finset.card (subtype_map (· ∈ Z) (s := E))
  have inject : Set.InjOn parts F := by
    intro E he D hd eq
    simpa only [recover E (sized E he).1, recover D (sized D hd).1] using congrArg join eq
  have size' (p) (hp : p ∈ F.image parts) : p.1.card = i ∧ p.2.card = j := by
    obtain ⟨E, he, rfl⟩ := mem_image.mp hp
    exact ⟨(cardParts E X).trans (sized E he).2.1, (cardParts E Y).trans (sized E he).2.2⟩
  have cap (u : Fin h → Finset X) (v : Fin h → Finset Y)
      (us : ∀ k, (u k).card = i) (vs : ∀ k, (v k).card = j)
      (ud : ∀ k l, k ≠ l → Disjoint (u k) (u l)) (vd : ∀ k l, k ≠ l → Disjoint (v k) (v l)) :
      (univ.filter (fun k => (u k, v k) ∈ F.image parts)).card ≤ b := by
    let g (k : Fin h) := join (u k, v k)
    have sub {Z : Finset α} (S : Finset Z) : S.map (Function.Embedding.subtype _) ⊆ Z :=
      fun _ hx => S.property_of_mem_map_subtype hx
    have sep (k l : Fin h) (ne : k ≠ l) : Disjoint (g k) (g l) := by
      dsimp [g, join]
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨(disjoint_map _).mpr (ud k l ne), apart.mono (sub _) (sub _)⟩,
        apart.symm.mono (sub _) (sub _), (disjoint_map _).mpr (vd k l ne)⟩
    have nonempty (k : Fin h) : (g k).Nonempty := by
      have left : ((u k).map (Function.Embedding.subtype _)).card ≤ (g k).card :=
        card_le_card subset_union_left
      have right : ((v k).map (Function.Embedding.subtype _)).card ≤ (g k).card :=
        card_le_card subset_union_right
      rw [card_map, us] at left
      rw [card_map, vs] at right
      exact card_pos.mp (by omega)
    have gi : Function.Injective g := by
      intro k l eq
      by_contra ne
      exact (nonempty l).ne_empty (disjoint_self.mp (eq ▸ sep k l ne))
    by_contra! big
    obtain ⟨J, subJ, hc⟩ := exists_subset_card_eq
      (s := univ.filter (fun k => (u k, v k) ∈ F.image parts)) (n := b+1) big
    apply free
    refine ⟨J.image g, image_subset_iff.mpr ?_, by rw [card_image_of_injective _ gi, hc], ?_⟩
    · intro k hk
      obtain ⟨E, he, eq⟩ := mem_image.mp (mem_filter.mp (subJ hk)).2
      change join (u k, v k) ∈ F
      rw [← eq, recover E (sized E he).1]
      exact he
    · intro E he D hd ne
      obtain ⟨k, _, rfl⟩ := mem_image.mp he
      obtain ⟨l, _, rfl⟩ := mem_image.mp hd
      exact sep k l (fun eq => ne (congrArg g eq))
  have bound := packing_average (α := X) (β := Y) i j h b (by simpa using roomX)
    (by simpa using roomY) (F.image parts) size' cap
  simpa only [card_image_of_injOn inject, Fintype.card_coe] using bound

/-- Apply the product bound to one intersection-size class of a mixed family. -/
theorem filtered_packing_fraction {α : Type*} [DecidableEq α] (X Y : Finset α)
    (i j h b : ℕ) (apart : Disjoint X Y) (positive : 0 < i + j)
    (roomX : h*i ≤ X.card) (roomY : h*j ≤ Y.card) (H : Finset (Finset α))
    (inside : ∀ E ∈ H, E ⊆ X ∪ Y)
    (free : ¬ (H.filter (fun E => (E ∩ X).card = i ∧ (E ∩ Y).card = j)).HasHypergraphMatching (b+1)) :
    h * (H.filter (fun E => (E ∩ X).card = i ∧ (E ∩ Y).card = j)).card ≤
      b * (X.card.choose i * Y.card.choose j) :=
  packing_fraction X Y i j h b apart positive roomX roomY _
    (fun E he => ⟨inside E (mem_filter.mp he).1, (mem_filter.mp he).2⟩) free

/-- The intersection-size class contains exactly the product of the two binomial coefficients. -/
theorem card_layer {α : Type*} [DecidableEq α] (X Y : Finset α) (i j : ℕ)
    (apart : Disjoint X Y) :
    ((X ∪ Y).powerset.filter (fun E => (E ∩ X).card = i ∧ (E ∩ Y).card = j)).card =
      X.card.choose i * Y.card.choose j := by
  classical
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  have recover (E : Finset α) (sub : E ⊆ X ∪ Y) : (E ∩ X) ∪ (E ∩ Y) = E := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr sub]
  apply card_bij (fun E _ => (E ∩ X, E ∩ Y))
  · intro E he
    obtain ⟨_, hx, hy⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hx⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, hy⟩⟩
  · intro E he D hd eq
    have un := congrArg (fun p : Finset α × Finset α => p.1 ∪ p.2) eq
    simpa only [recover E (mem_powerset.mp (mem_filter.mp he).1),
      recover D (mem_powerset.mp (mem_filter.mp hd).1)] using un
  · rintro ⟨U,V⟩ hp
    obtain ⟨hU, hV⟩ := mem_product.mp hp
    obtain ⟨ux, uc⟩ := mem_powersetCard.mp hU
    obtain ⟨vy, vc⟩ := mem_powersetCard.mp hV
    have left : (U ∪ V) ∩ X = U := by
      rw [union_inter_distrib_right, inter_eq_left.mpr ux,
        disjoint_iff_inter_eq_empty.mp (apart.symm.mono_left vy), union_empty]
    have right : (U ∪ V) ∩ Y = V := by
      rw [union_inter_distrib_right, inter_eq_left.mpr vy,
        disjoint_iff_inter_eq_empty.mp (apart.mono_left ux), empty_union]
    exact ⟨U ∪ V, mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union ux vy),
      (congrArg Finset.card left).trans uc, (congrArg Finset.card right).trans vc⟩, Prod.ext left right⟩

/-- At least the fraction `(h-b)/h` of all cells is missing. The form without
division also holds when `h = 0` or `b ≥ h`. -/
theorem missing_packing_fraction {α : Type*} [DecidableEq α] (X Y : Finset α)
    (i j h b : ℕ) (apart : Disjoint X Y) (positive : 0 < i + j)
    (roomX : h*i ≤ X.card) (roomY : h*j ≤ Y.card) (F : Finset (Finset α))
    (sized : ∀ E ∈ F, E ⊆ X ∪ Y ∧ (E ∩ X).card = i ∧ (E ∩ Y).card = j)
    (free : ¬ F.HasHypergraphMatching (b+1)) :
    (h-b) * (X.card.choose i * Y.card.choose j) ≤ h *
      (((X ∪ Y).powerset.filter (fun E => (E ∩ X).card = i ∧ (E ∩ Y).card = j)) \ F).card := by
  have sub : F ⊆ (X ∪ Y).powerset.filter (fun E => (E ∩ X).card = i ∧ (E ∩ Y).card = j) :=
    fun E he => mem_filter.mpr ⟨mem_powerset.mpr (sized E he).1, (sized E he).2⟩
  rw [card_sdiff_of_subset sub, card_layer X Y i j apart, Nat.sub_mul, Nat.mul_sub_left_distrib]
  exact Nat.sub_le_sub_left (packing_fraction X Y i j h b apart positive roomX roomY F sized free) _

end Erdos1020.CliqueDeficit.ProductLayer

namespace Erdos1020.StarDescent

open Finset OMA.R_Erdos1020_erdos_1020_R2

private lemma vandermonde_range (m q r : ℕ) :
    (m + q).choose r = ∑ j ∈ range (r + 1), m.choose j * q.choose (r - j) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The reference family decomposes into its layers on the core. -/
theorem star_layers (m s q r : ℕ) :
    (m + q).choose r - (m - s + q).choose r =
      ∑ j ∈ range (r + 1), (m.choose j - (m-s).choose j) * q.choose (r-j) := by
  have per (j : ℕ) :
      (m.choose j - (m-s).choose j) * q.choose (r-j) + (m-s).choose j * q.choose (r-j) =
      m.choose j * q.choose (r-j) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.choose_le_choose j (Nat.sub_le _ _))]
  have h := sum_congr (s₁ := range (r+1)) rfl (fun j _ => per j)
  rw [sum_add_distrib, ← vandermonde_range, ← vandermonde_range] at h
  omega

/-- Sum a function of cardinality over the proper traces. -/
theorem proper_layers {α : Type*} (H : Finset (Finset α)) (r : ℕ) (g : ℕ → ℕ) :
    (∑ T ∈ H.filter (fun A => A.card < r), g T.card) =
      ∑ j ∈ range r, (H.filter (fun T => T.card = j)).card * g j := by
  classical
  have per (j : ℕ) : (H.filter (fun T => T.card = j)).card * g j =
      ∑ T ∈ H, if T.card = j then g j else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
  rw [sum_congr rfl (fun j _ => per j), sum_comm, sum_filter]
  apply sum_congr rfl
  intro T hT
  simp [Finset.mem_range]

private lemma row_identity {a b x y : ℕ} (hab : a ≤ b) (hxy : x ≤ y) :
    a*y + b*x + (b-a)*(y-x) = a*x + b*y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hxy
  simp only [Nat.add_sub_cancel_left]
  ring

/-- If all proper trace layers are below their star sizes, the missing
singleton layer gives an additional explicit decrease in the excess. -/
theorem singleton_saving (a : ℕ → ℕ) (m s r q u : ℕ) (hs : s ≤ m) (hr : 1 < r) (hqu : q ≤ u)
    (empty_one : a 1 = 0) (cap : ∀ j < r, a j ≤ m.choose j - (m-s).choose j) :
    let W := fun t => ∑ j ∈ range r, a j * t.choose (r-j)
    let S := fun t => (m + t).choose r - (m - s + t).choose r
    W u + S q + s * (u.choose (r-1) - q.choose (r-1)) ≤ W q + S u := by
  classical
  let b := fun j => m.choose j - (m-s).choose j
  let debt := fun j => (b j - a j) * (u.choose (r-j) - q.choose (r-j))
  have row (j : ℕ) (hj : j ∈ range r) :
      a j * u.choose (r-j) + b j * q.choose (r-j) + debt j =
      a j * q.choose (r-j) + b j * u.choose (r-j) := by
    have ha : a j ≤ b j := cap j (mem_range.mp hj)
    have hq := Nat.choose_le_choose (r-j) hqu
    exact row_identity ha hq
  have sumRows := sum_congr (s₁ := range r) rfl row
  simp only [sum_add_distrib] at sumRows
  have single := single_le_sum (f := debt) (fun j _ => Nat.zero_le (debt j)) (mem_range.mpr hr)
  have b1 : b 1 = s := by simp [b]; omega
  simp only [debt, empty_one, Nat.sub_zero, b1] at single
  change s * (u.choose (r-1) - q.choose (r-1)) ≤ ∑ j ∈ range r, debt j at single
  dsimp only
  rw [star_layers m s q r, star_layers m s u r, sum_range_succ, sum_range_succ]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.mul_one]
  change (∑ j ∈ range r, a j * u.choose (r-j)) +
    ((∑ j ∈ range r, b j * q.choose (r-j)) + b r) + _ ≤
    (∑ j ∈ range r, a j * q.choose (r-j)) + ((∑ j ∈ range r, b j * u.choose (r-j)) + b r)
  omega

/-- Relabel a single layer on the core, as in the project's merged trace reduction. -/
private lemma layer_le_f {N : ℕ} (B : Finset (Fin N)) (H : Finset (Finset (Fin N)))
    (inside : ∀ T ∈ H, T ⊆ B) (k j : ℕ) (free : ¬ H.HasHypergraphMatching k) :
    (H.filter (fun T => T.card = j)).card ≤ Erdos1020.f B.card j k := by
  classical
  let C := H.filter (fun T => T.card = j)
  let e := (B.orderEmbOfFin (rfl : B.card = B.card)).toEmbedding
  have ground : univ.map e = B := B.map_orderEmbOfFin_univ rfl
  have sub : C ⊆ B.powersetCard j := fun _ ht =>
    mem_powersetCard.mpr ⟨inside _ (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  rw [← ground, powersetCard_map] at sub
  obtain ⟨L, hL, heq⟩ := subset_map_iff.mp sub
  have noMatch : ¬ L.HasHypergraphMatching k := by
    rintro ⟨M, hM, hc, hd⟩
    apply free
    refine ⟨M.map (mapEmbedding e).toEmbedding, ?_, (card_map _).trans hc, ?_⟩
    · have hsub : M.map (mapEmbedding e).toEmbedding ⊆ L.map (mapEmbedding e).toEmbedding :=
        map_subset_map.mpr hM
      rw [← heq] at hsub
      exact hsub.trans (filter_subset _ _)
    · intro A ha D hd' hne
      obtain ⟨a, haM, rfl⟩ := mem_map.mp ha
      obtain ⟨d, hdM, rfl⟩ := mem_map.mp hd'
      exact (disjoint_map e).mpr (hd haM hdM (fun h => hne (h ▸ rfl)))
  change C.card ≤ _
  rw [heq, card_map]
  exact le_f L hL noMatch

/-- Either the weighted family gains less than the star by at least the
singleton allowance, or the extremal
number on the core violates the original upper bound at a smaller rank. -/
theorem saving_or_lower_counterexample {N : ℕ} (B : Finset (Fin N))
    (H : Finset (Finset (Fin N))) (r k q u : ℕ) (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hB : B.card = r*k-1) (hqu : q ≤ u)
    (sized : ∀ T ∈ H, T ⊆ B ∧ 2 ≤ T.card) (free : ¬ H.HasHypergraphMatching k) :
    let W := fun t => ∑ A ∈ H.filter (fun T => T.card < r), t.choose (r-A.card)
    let S := fun t => (B.card+t).choose r - (B.card-(k-1)+t).choose r
    (W u + S q + (k-1) * (u.choose (r-1) - q.choose (r-1)) ≤ W q + S u) ∨
      ∃ j : ℕ, 3 ≤ j ∧ j < r ∧
        max ((j*k-1).choose j) (B.card.choose j - (B.card-k+1).choose j) < Erdos1020.f B.card j k := by
  classical
  dsimp only
  by_cases bad : ∃ j : ℕ, 3 ≤ j ∧ j < r ∧
      max ((j*k-1).choose j) (B.card.choose j - (B.card-k+1).choose j) < Erdos1020.f B.card j k
  · exact Or.inr bad
  left
  have base := Nat.mul_le_mul_right k hr
  have hkB : k ≤ B.card := by omega
  have denom : B.card - k + 1 = B.card - (k-1) := by omega
  let a := fun j => (H.filter (fun T => T.card = j)).card
  have small (j) (hj : j < 2) : a j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    have h := mem_filter.mp ht
    have := (sized T h.1).2
    omega
  have caps (j) (hj : j < r) : a j ≤ B.card.choose j - (B.card-(k-1)).choose j := by
    by_cases hsmall : j < 2
    · rw [small j hsmall]; omega
    apply (layer_le_f B H (fun T h => (sized T h).1) k j free).trans
    rw [← denom]
    by_cases htwo : j = 2
    · subst j
      apply Shifting.f_of_support 2 k B.card _ (by omega) hkB
      exact Shifting.support_two k (by omega) B.card (by omega) le_rfl
    have hj' : j + 1 ≤ r := by omega
    have hprod := Nat.mul_le_mul_right k hj'
    rw [Nat.succ_mul] at hprod
    have dom := star_large j k B.card (by omega) hk (by omega)
    have hle : Erdos1020.f B.card j k ≤ max ((j*k-1).choose j)
        (B.card.choose j - (B.card-k+1).choose j) :=
      le_of_not_gt (fun h => bad ⟨j, by omega, hj, h⟩)
    simpa only [max_eq_right dom] using hle
  have result := singleton_saving a B.card (k-1) r q u (by omega) (by omega) hqu (small 1 (by omega)) caps
  rw [proper_layers H r (fun j => u.choose (r-j)), proper_layers H r (fun j => q.choose (r-j))]
  exact result

/-- If the singleton allowance covers the previous clique-to-star gap, the
clique estimate propagates one step to the star estimate. Any failure of
this implication yields a strictly lower-rank violation on the core. -/
theorem cross_with_credit {N : ℕ} (B : Finset (Fin N)) (H : Finset (Finset (Fin N)))
    (r k q : ℕ) (hr : 3 ≤ r) (hk : 2 ≤ k) (hB : B.card = r*k-1)
    (sized : ∀ T ∈ H, T ⊆ B ∧ 2 ≤ T.card) (free : ¬ H.HasHypergraphMatching k) :
    let full := (H.filter (fun T => T.card = r)).card
    let W := fun t => ∑ A ∈ H.filter (fun T => T.card < r), t.choose (r-A.card)
    let S := fun t => (B.card+t).choose r - (B.card-(k-1)+t).choose r
    full + W q ≤ B.card.choose r →
    B.card.choose r - S q ≤ (k-1) * q.choose (r-2) →
    full + W (q+1) ≤ S (q+1) ∨
      ∃ j : ℕ, 3 ≤ j ∧ j < r ∧
        max ((j*k-1).choose j) (B.card.choose j - (B.card-k+1).choose j) < Erdos1020.f B.card j k := by
  dsimp only
  intro clique gap
  rcases saving_or_lower_counterexample B H r k q (q+1) hr hk hB (by omega) sized free with h | h
  · left
    have pascal := Nat.choose_succ_succ q (r-2)
    rw [show (r-2).succ = r-1 by omega] at pascal
    change (q+1).choose (r-1) = q.choose (r-2) + q.choose (r-1) at pascal
    have diff : (q+1).choose (r-1) - q.choose (r-1) = q.choose (r-2) := by omega
    dsimp only at h
    rw [diff] at h
    omega
  · exact Or.inr h

end Erdos1020.StarDescent

namespace Erdos1020.CliqueDeficit.StarPatch

open Finset

/-- Every escaping edge leaves a product of single-center short sets. A
matching in that product would extend the escaping edge. Counting all such
products forces holes in at least one full star fiber's worth of punctures. -/
theorem escaping_cost {α : Type*} [DecidableEq α] (S Y : Finset α) (H : Finset (Finset α))
    (p s : ℕ) (hs : 0 < s) (sizeS : S.card = s) (apart : Disjoint S Y)
    (free : ¬ H.HasHypergraphMatching (s+1)) (E : Finset α) (he : E ∈ H)
    (esc : Disjoint E S) (room : s*(p-1) ≤ (Y \ E).card) :
    (Y \ E).card.choose (p-1) ≤
      (((S ∪ Y).powersetCard ((p-1)+1)).filter (fun T => (T ∩ S).card=1) \ H).card := by
  classical
  let U := Y \ E
  have sep : Disjoint S U := apart.mono_right sdiff_subset
  let L := (S ∪ U).powerset.filter (fun T => (T ∩ S).card=1 ∧ (T ∩ U).card=p-1)
  let F := L ∩ H
  have fits (T) (ht : T ∈ L) : T ⊆ S ∪ U ∧ (T ∩ S).card=1 ∧ (T ∩ U).card=p-1 := by
    rcases mem_filter.mp ht with ⟨sub, form⟩
    exact ⟨mem_powerset.mp sub,form⟩
  have escU : Disjoint E U := disjoint_left.mpr (fun _ hE hU => (mem_sdiff.mp hU).2 hE)
  have noMatch : ¬ F.HasHypergraphMatching ((s-1)+1) := by
    rintro ⟨M, sub, count, pw⟩
    have each (T) (ht : T ∈ M) := fits T (mem_inter.mp (sub ht)).1
    have eOut : E ∉ M := by
      intro hm
      have h := (each E hm).2.1
      rw [disjoint_iff_inter_eq_empty.mp esc, card_empty] at h
      omega
    apply free
    refine ⟨insert E M, insert_subset he (fun T h => (mem_inter.mp (sub h)).2),
      by rw [card_insert_of_notMem eOut, count]; omega, ?_⟩
    intro A hA B hB ne
    have separate (T) (ht : T ∈ M) : Disjoint E T :=
      (disjoint_union_right.mpr ⟨esc,escU⟩).mono_right (each T ht).1
    rcases mem_insert.mp hA with rfl | a <;> rcases mem_insert.mp hB with rfl | b
    · exact (ne rfl).elim
    · exact separate B b
    · exact (separate A a).symm
    · exact pw a b ne
  have bound := ProductLayer.missing_packing_fraction S U 1 (p-1) s (s-1) sep (by omega)
    (by simp [sizeS]) room F (fun T ht => fits T (mem_inter.mp ht).1) noMatch
  change (s-(s-1))*(S.card.choose 1*U.card.choose (p-1)) ≤ s*(L \ F).card at bound
  rw [show s-(s-1)=1 by omega, one_mul, Nat.choose_one_right, sizeS] at bound
  apply (Nat.le_of_mul_le_mul_left bound hs).trans
  apply card_le_card
  intro T ht
  obtain ⟨inL, outF⟩ := mem_sdiff.mp ht
  obtain ⟨sub, cntS, cntU⟩ := fits T inL
  have disj : Disjoint (T ∩ S) (T ∩ U) := sep.mono inter_subset_right inter_subset_right
  have add := card_union_of_disjoint disj
  rw [← inter_union_distrib_left, inter_eq_left.mpr sub, cntS, cntU] at add
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨sub.trans (union_subset_union Subset.rfl sdiff_subset), by omega⟩,cntS⟩,
    fun hh => outF (mem_inter.mpr ⟨inL,hh⟩)⟩

/-- A small enough number of missing single-center punctures forces every
member of the mixed family to meet the proposed `s` centers. -/
theorem cover_of_few_holes {α : Type*} [DecidableEq α] (S Y : Finset α) (H : Finset (Finset α))
    (p s : ℕ) (hp : 0 < p) (hs : 0 < s) (sizeS : S.card = s) (sizeY : Y.card = p*s+p)
    (apart : Disjoint S Y) (sized : ∀ E ∈ H, E.card ≤ p+1)
    (free : ¬ H.HasHypergraphMatching (s+1))
    (holes : (((S ∪ Y).powersetCard p).filter (fun T => (T ∩ S).card=1) \ H).card <
      (p*s-1).choose (p-1)) : ∀ E ∈ H, ¬ Disjoint E S := by
  intro E he esc
  have lower : p*s-1 ≤ (Y \ E).card := by
    have h := card_le_card (inter_subset_left (s₁ := E) (s₂ := Y))
    rw [card_sdiff,sizeY]
    have hE := sized E he
    omega
  have product := Nat.mul_add s (p-1) 1
  rw [show p-1+1=p by omega, Nat.mul_one, Nat.mul_comm s p] at product
  have count := escaping_cost S Y H p s hs sizeS apart free E he esc (by omega)
  rw [show p-1+1=p by omega] at count
  exact (not_lt_of_ge ((Nat.choose_le_choose (p-1) lower).trans count)) holes

/-- The forced cover gives the star bound at every tail length. -/
theorem weighted_star {α : Type*} [DecidableEq α] (S Y : Finset α) (H : Finset (Finset α))
    (p s q : ℕ) (hp : 0 < p) (hs : 0 < s) (sizeS : S.card = s) (sizeY : Y.card=p*s+p)
    (apart : Disjoint S Y) (inside : ∀ E ∈ H, E ⊆ S ∪ Y)
    (sized : ∀ E ∈ H, E.card ≤ p+1) (free : ¬ H.HasHypergraphMatching (s+1))
    (holes : (((S ∪ Y).powersetCard p).filter (fun T => (T ∩ S).card=1) \ H).card <
      (p*s-1).choose (p-1)) :
    (∑ j ∈ range (p+1+1), (H.filter (fun T => T.card=j)).card * q.choose (p+1-j)) ≤
      ((S ∪ Y).card+q).choose (p+1) - (Y.card+q).choose (p+1) := by
  have cover := cover_of_few_holes S Y H p s hp hs sizeS sizeY apart sized free holes
  have total : (S ∪ Y).card - s = Y.card := by rw [card_union_of_disjoint apart,sizeS]; omega
  rw [← total, StarDescent.star_layers]
  apply sum_le_sum
  intro j hj
  apply Nat.mul_le_mul_right
  have sub : H.filter (fun T => T.card=j) ⊆ (S ∪ Y).powersetCard j \ Y.powersetCard j := by
    intro T ht
    obtain ⟨hh, card⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨inside T hh,card⟩,
      fun h => cover T hh (apart.symm.mono_left (mem_powersetCard.mp h).1)⟩
  have h := card_le_card sub
  rw [card_sdiff_of_subset (powersetCard_mono subset_union_right), card_powersetCard,
    card_powersetCard, ← total] at h
  exact h

end Erdos1020.CliqueDeficit.StarPatch

namespace Erdos1020.Neon.StarSpectralLean

open Finset Matrix
open Erdos1020.CompletedResiduals.Kneser (neighbors_containing avoidance)

section RationalDefs

variable {α : Type*} [DecidableEq α]

/-- Uniform expectation over `m`-subsets of `Y`. -/
def expect (Y : Finset α) (m : ℕ) (f : Finset α → ℚ) : ℚ :=
  (∑ T ∈ Y.powersetCard m, f T) / (Y.card.choose m : ℚ)

/-- Normalized bipartite disjointness operator from `k`-subsets to `r`-subsets of `Y`. -/
def bipartiteOp (Y : Finset α) (k r : ℕ) (f : Finset α → ℚ) (E : Finset α) : ℚ :=
  (∑ T ∈ Y.powersetCard k, if Disjoint E T then f T else 0) / ((Y.card - r).choose k : ℚ)

/-- Level-1 Fourier coefficient `a_i` of `f` on `k`-subsets of `Y`. -/
def level1Coeff (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) (i : α) : ℚ :=
  ((∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0) -
    (k : ℚ) / (Y.card : ℚ) * (∑ T ∈ Y.powersetCard k, f T)) /
  ((Y.card - 2).choose (k - 1) : ℚ)

/-- Exact Johnson level-1 projection `f^{=1}(T) = ∑_{i ∈ T} a_i`. -/
def proj1 (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) (T : Finset α) : ℚ :=
  ∑ i ∈ T, level1Coeff Y k f i

/-- Higher-level component `f^{≥2}(T) = f(T) - E[f] - f^{=1}(T)`. -/
def projGe2 (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) (T : Finset α) : ℚ :=
  f T - expect Y k f - proj1 Y k f T

/-- First squared singular value of the bipartite disjointness operator `B`. -/
def sigma1Sq (y k r : ℕ) : ℚ :=
  ((r * k : ℕ) : ℚ) / (((y - r) * (y - k) : ℕ) : ℚ)

/-- Second squared singular value of the bipartite disjointness operator `B`. -/
def sigma2Sq (y k r : ℕ) : ℚ :=
  ((r * (r - 1) * k * (k - 1) : ℕ) : ℚ) /
    (((y - r) * (y - r - 1) * (y - k) * (y - k - 1) : ℕ) : ℚ)

lemma sigma1Sq_nonneg (y k r : ℕ) : 0 ≤ sigma1Sq y k r := by
  unfold sigma1Sq; positivity

lemma sigma2Sq_nonneg (y k r : ℕ) : 0 ≤ sigma2Sq y k r := by
  unfold sigma2Sq; positivity

lemma sigma2Sq_div_sigma1Sq (y k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hy : k + r + 1 ≤ y) :
    sigma2Sq y k r = sigma1Sq y k r *
      (((r - 1) * (k - 1) : ℕ) : ℚ) / (((y - r - 1) * (y - k - 1) : ℕ) : ℚ) := by
  unfold sigma1Sq sigma2Sq
  have h1 : ((y - r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - r ≠ 0 by omega)
  have h2 : ((y - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - k ≠ 0 by omega)
  have h3 : ((y - r - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - r - 1 ≠ 0 by omega)
  have h4 : ((y - k - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - k - 1 ≠ 0 by omega)
  push_cast
  field_simp [h1, h2, h3, h4]

end RationalDefs

section CombinatorialHelpers

variable {α : Type*} [DecidableEq α]

lemma choose_sub_le_choose (n m d : ℕ) (hd : d ≤ m) (hm : m ≤ n) :
    (n - d).choose (m - d) ≤ n.choose m := by
  induction d generalizing n m with
  | zero => simp
  | succ d ih =>
    have h1 : (n - (d + 1)).choose (m - (d + 1)) ≤ (n - d).choose (m - d) := by
      have hnd : n - d = (n - (d + 1)) + 1 := by omega
      have hmd : m - d = (m - (d + 1)) + 1 := by omega
      rw [hnd, hmd, Nat.choose_succ_succ]
      omega
    exact h1.trans (ih n m (by omega) hm)

lemma choose_mul_choose_comm (y k r : ℕ) (h : k + r ≤ y) :
    y.choose k * (y - k).choose r = y.choose r * (y - r).choose k := by
  have h1 := Nat.choose_mul (n := y) (k := y - r) (s := k) (by omega)
  rw [Nat.choose_symm (by omega : r ≤ y)] at h1
  have h2 : y - k - (y - r - k) = r := by omega
  rw [← Nat.choose_symm (n := y - k) (k := y - r - k) (by omega), h2] at h1
  exact h1.symm

lemma choose_pred_eq_mul_div {R : Type*} [Field R] [CharZero R]
    (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) :
    ((a - 1).choose (b - 1) : R) / (a.choose b : R) = (b : R) / (a : R) := by
  have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at h
  have hR : (a : R) * ((a - 1).choose (b - 1) : R) = (a.choose b : R) * (b : R) := by
    exact_mod_cast h
  have ha : (a : R) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hc : (a.choose b : R) ≠ 0 := by exact_mod_cast (Nat.choose_pos hab).ne'
  rw [div_eq_div_iff hc ha]
  linear_combination hR

lemma choose_pred2_eq_mul_div {R : Type*} [Field R] [CharZero R]
    (a b : ℕ) (hb : 2 ≤ b) (hab : b ≤ a) :
    ((a - 2).choose (b - 2) : R) / (a.choose b : R) =
      ((b * (b - 1) : ℕ) : R) / ((a * (a - 1) : ℕ) : R) := by
  have h1 := choose_pred_eq_mul_div (R := R) a b (by omega) hab
  have h2 := choose_pred_eq_mul_div (R := R) (a - 1) (b - 1) (by omega) (by omega)
  rw [show a - 1 - 1 = a - 2 by omega, show b - 1 - 1 = b - 2 by omega] at h2
  have hc1 : ((a - 1).choose (b - 1) : R) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b - 1 ≤ a - 1)).ne'
  calc ((a - 2).choose (b - 2) : R) / (a.choose b : R)
      = (((a - 2).choose (b - 2) : R) / ((a - 1).choose (b - 1) : R)) *
          (((a - 1).choose (b - 1) : R) / (a.choose b : R)) := by
        field_simp [hc1]
    _ = ((b - 1 : ℕ) : R) / ((a - 1 : ℕ) : R) * ((b : R) / (a : R)) := by rw [h2, h1]
    _ = ((b * (b - 1) : ℕ) : R) / ((a * (a - 1) : ℕ) : R) := by push_cast; ring

lemma card_filter_mem_powersetCard (Y : Finset α) (k : ℕ) (i : α) (hi : i ∈ Y) (hk : 1 ≤ k) :
    ((Y.powersetCard k).filter (i ∈ ·)).card = (Y.card - 1).choose (k - 1) := by
  have h := Finset.card_filter_powersetCard_subset ({i} : Finset α) Y k
    (singleton_subset_iff.mpr hi) (by simpa using hk)
  simpa using h

lemma card_filter_mem_pair_powersetCard (Y : Finset α) (k : ℕ) (i j : α)
    (hi : i ∈ Y) (hj : j ∈ Y) (hne : i ≠ j) :
    ((Y.powersetCard k).filter (fun T => i ∈ T ∧ j ∈ T)).card =
      if k < 2 then 0 else (Y.card - 2).choose (k - 2) := by
  split_ifs with hk
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTc, hiT, hjT⟩ := mem_filter.mp hT
    have hcard := (mem_powersetCard.mp hTc).2
    have hsub : ({i, j} : Finset α) ⊆ T := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact hiT
      · rwa [mem_singleton.mp hx]
    have h2 : 2 ≤ T.card := by
      calc 2 = ({i, j} : Finset α).card := (card_pair hne).symm
        _ ≤ T.card := card_le_card hsub
    omega
  · have h := Finset.card_filter_powersetCard_subset ({i, j} : Finset α) Y k
      (by intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact hi
          · rwa [mem_singleton.mp hx])
      (by rw [card_pair hne]; omega)
    rw [card_pair hne] at h
    convert h using 2
    ext T
    simp only [mem_filter, insert_subset_iff, singleton_subset_iff]

lemma sum_mem_linear {R : Type*} [CommRing R] (Y : Finset α) (k : ℕ)
    (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (a : α → R) (hsum : ∑ j ∈ Y, a j = 0) (i : α) (hi : i ∈ Y) :
    (∑ T ∈ Y.powersetCard k, if i ∈ T then ∑ j ∈ T, a j else 0) =
      ((Y.card - 2).choose (k - 1) : R) * a i := by
  have step1 : (∑ T ∈ Y.powersetCard k, if i ∈ T then ∑ j ∈ T, a j else 0) =
      ∑ j ∈ Y, a j * (((Y.powersetCard k).filter (fun T => i ∈ T ∧ j ∈ T)).card : R) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, if i ∈ T then ∑ j ∈ T, a j else 0) =
        ∑ T ∈ Y.powersetCard k, ∑ j ∈ Y, if i ∈ T ∧ j ∈ T then a j else 0 := by
      apply sum_congr rfl
      intro T hT
      have hTY := (mem_powersetCard.mp hT).1
      by_cases hiT : i ∈ T
      · simp only [hiT, true_and, if_true]
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY]
      · simp [hiT]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [step1]
  rw [← add_sum_erase Y _ hi]
  have hdiag : ((Y.powersetCard k).filter (fun T => i ∈ T ∧ i ∈ T)).card =
      (Y.card - 1).choose (k - 1) := by
    have : (Y.powersetCard k).filter (fun T => i ∈ T ∧ i ∈ T) =
        (Y.powersetCard k).filter (i ∈ ·) := by ext T; simp
    rw [this, card_filter_mem_powersetCard Y k i hi hk]
  rw [hdiag]
  let off : ℕ := if k < 2 then 0 else (Y.card - 2).choose (k - 2)
  have hoff : ∑ j ∈ Y.erase i, a j * (((Y.powersetCard k).filter (fun T => i ∈ T ∧ j ∈ T)).card : R) =
      (off : R) * ∑ j ∈ Y.erase i, a j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hne : i ≠ j := (mem_erase.mp hj).1.symm
    have hjY : j ∈ Y := (mem_erase.mp hj).2
    rw [card_filter_mem_pair_powersetCard Y k i j hi hjY hne]
    dsimp [off]
    ring
  rw [hoff]
  have herase : ∑ j ∈ Y.erase i, a j = -a i := by
    have h := add_sum_erase Y a hi
    rw [hsum] at h
    linear_combination h
  rw [herase]
  have hpascal : ((Y.card - 1).choose (k - 1) : R) - (off : R) =
      ((Y.card - 2).choose (k - 1) : R) := by
    dsimp [off]
    split_ifs with hk2
    · have hk1 : k = 1 := by omega
      subst hk1; simp
    · have hnat : (Y.card - 1).choose (k - 1) =
          (Y.card - 2).choose (k - 2) + (Y.card - 2).choose (k - 1) := by
        have h1 : Y.card - 1 = (Y.card - 2) + 1 := by omega
        have h2 : k - 1 = (k - 2) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ]
      have hR : ((Y.card - 1).choose (k - 1) : R) =
          ((Y.card - 2).choose (k - 2) : R) + ((Y.card - 2).choose (k - 1) : R) := by
        rw [← Nat.cast_add, hnat]
      linear_combination hR
  linear_combination a i * hpascal

lemma sum_linear_eq_zero {R : Type*} [CommRing R] (Y : Finset α) (k : ℕ)
    (hk : 1 ≤ k) (a : α → R) (hsum : ∑ i ∈ Y, a i = 0) :
    (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, a i) = 0 := by
  have step : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, a i) =
      ∑ i ∈ Y, a i * (((Y.powersetCard k).filter (i ∈ ·)).card : R) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, a i) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, if i ∈ T then a i else 0 := by
      apply sum_congr rfl
      intro T hT
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hT).1]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [step]
  have hconst : ∑ i ∈ Y, a i * (((Y.powersetCard k).filter (i ∈ ·)).card : R) =
      ((Y.card - 1).choose (k - 1) : R) * ∑ i ∈ Y, a i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [card_filter_mem_powersetCard Y k i hi hk, mul_comm]
  rw [hconst, hsum, mul_zero]

end CombinatorialHelpers

section ProjectionProps

variable {α : Type*} [DecidableEq α]

lemma sum_degSum (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) :
    (∑ i ∈ Y, ∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0) =
      (k : ℚ) * ∑ T ∈ Y.powersetCard k, f T := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro T hT
  have hTY := (mem_powersetCard.mp hT).1
  have hTc := (mem_powersetCard.mp hT).2
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY, sum_const, nsmul_eq_mul, hTc]

lemma sum_level1Coeff_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    ∑ i ∈ Y, level1Coeff Y k f i = 0 := by
  unfold level1Coeff
  rw [← sum_div, sum_sub_distrib, sum_degSum, sum_const, nsmul_eq_mul]
  have hy0 : (Y.card : ℚ) ≠ 0 := by exact_mod_cast (show Y.card ≠ 0 by omega)
  have hnum : (k : ℚ) * (∑ T ∈ Y.powersetCard k, f T) -
      (Y.card : ℚ) * ((k : ℚ) / (Y.card : ℚ) * ∑ T ∈ Y.powersetCard k, f T) = 0 := by
    field_simp [hy0]; ring
  rw [hnum, zero_div]

lemma sum_proj1_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    ∑ T ∈ Y.powersetCard k, proj1 Y k f T = 0 :=
  sum_linear_eq_zero Y k hk (level1Coeff Y k f) (sum_level1Coeff_eq_zero Y k hk hy f)

lemma expect_proj1_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    expect Y k (proj1 Y k f) = 0 := by
  unfold expect
  rw [sum_proj1_eq_zero Y k hk hy f, zero_div]

lemma sum_mem_proj1 (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) (i : α) (hi : i ∈ Y) :
    (∑ T ∈ Y.powersetCard k, if i ∈ T then proj1 Y k f T else 0) =
      (∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0) -
        (k : ℚ) / (Y.card : ℚ) * (∑ T ∈ Y.powersetCard k, f T) := by
  unfold proj1
  rw [sum_mem_linear Y k hk hy (level1Coeff Y k f) (sum_level1Coeff_eq_zero Y k hk hy f) i hi]
  unfold level1Coeff
  have hc : ((Y.card - 2).choose (k - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ Y.card - 2)).ne'
  field_simp [hc]

lemma sum_projGe2_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    ∑ T ∈ Y.powersetCard k, projGe2 Y k f T = 0 := by
  unfold projGe2
  simp only [sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul,
    sum_proj1_eq_zero Y k hk hy f, sub_zero]
  unfold expect
  have hc : (Y.card.choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ Y.card)).ne'
  field_simp [hc]
  ring

lemma sum_mem_projGe2_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) (i : α) (hi : i ∈ Y) :
    (∑ T ∈ Y.powersetCard k, if i ∈ T then projGe2 Y k f T else 0) = 0 := by
  have hsplit : (∑ T ∈ Y.powersetCard k, if i ∈ T then projGe2 Y k f T else 0) =
      (∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0) -
      (∑ T ∈ Y.powersetCard k, if i ∈ T then expect Y k f else 0) -
      (∑ T ∈ Y.powersetCard k, if i ∈ T then proj1 Y k f T else 0) := by
    simp only [projGe2, ← sum_sub_distrib]
    apply sum_congr rfl
    intro T _; split_ifs <;> ring
  rw [hsplit, sum_mem_proj1 Y k hk hy f i hi]
  have hconst : (∑ T ∈ Y.powersetCard k, if i ∈ T then expect Y k f else 0) =
      (k : ℚ) / (Y.card : ℚ) * (∑ T ∈ Y.powersetCard k, f T) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_mem_powersetCard Y k i hi hk]
    unfold expect
    have hrat := choose_pred_eq_mul_div (R := ℚ) Y.card k hk (by omega)
    calc ((Y.card - 1).choose (k - 1) : ℚ) * ((∑ T ∈ Y.powersetCard k, f T) / (Y.card.choose k : ℚ))
        = (((Y.card - 1).choose (k - 1) : ℚ) / (Y.card.choose k : ℚ)) *
            (∑ T ∈ Y.powersetCard k, f T) := by ring
      _ = (k : ℚ) / (Y.card : ℚ) * (∑ T ∈ Y.powersetCard k, f T) := by rw [hrat]
  rw [hconst]
  ring

lemma sum_proj1_mul_projGe2 (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    ∑ T ∈ Y.powersetCard k, proj1 Y k f T * projGe2 Y k f T = 0 := by
  have step : (∑ T ∈ Y.powersetCard k, proj1 Y k f T * projGe2 Y k f T) =
      ∑ i ∈ Y, level1Coeff Y k f i *
        (∑ T ∈ Y.powersetCard k, if i ∈ T then projGe2 Y k f T else 0) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, proj1 Y k f T * projGe2 Y k f T) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y,
          if i ∈ T then level1Coeff Y k f i * projGe2 Y k f T else 0 := by
      apply sum_congr rfl
      intro T hT
      unfold proj1
      rw [sum_mul, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powersetCard.mp hT).1]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro T _; split_ifs <;> ring
  rw [step]
  apply sum_eq_zero
  intro i hi
  rw [sum_mem_projGe2_eq_zero Y k hk hy f i hi, mul_zero]

lemma expect_mul_proj1 (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    expect Y k (fun T => f T * proj1 Y k f T) =
      expect Y k (fun T => (proj1 Y k f T) ^ 2) := by
  unfold expect
  congr 1
  have hdiff : ∑ T ∈ Y.powersetCard k, (f T * proj1 Y k f T - (proj1 Y k f T) ^ 2) = 0 := by
    have hrw : ∀ T, f T * proj1 Y k f T - (proj1 Y k f T) ^ 2 =
        expect Y k f * proj1 Y k f T + proj1 Y k f T * projGe2 Y k f T := by
      intro T; unfold projGe2; ring
    simp_rw [hrw, sum_add_distrib, ← mul_sum, sum_proj1_eq_zero Y k hk hy f,
      sum_proj1_mul_projGe2 Y k hk hy f]
    ring
  rw [sum_sub_distrib] at hdiff
  linarith

lemma expect_sub_mean_sq_eq (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    expect Y k (fun T => (f T - expect Y k f) ^ 2) =
      expect Y k (fun T => (proj1 Y k f T) ^ 2) +
      expect Y k (fun T => (projGe2 Y k f T) ^ 2) := by
  unfold expect
  rw [← add_div]
  congr 1
  have hexp : ∀ T, (f T - expect Y k f) ^ 2 =
      (proj1 Y k f T) ^ 2 + (projGe2 Y k f T) ^ 2 + 2 * (proj1 Y k f T * projGe2 Y k f T) := by
    intro T; unfold projGe2; ring
  have hsum : (∑ T ∈ Y.powersetCard k, (f T - expect Y k f) ^ 2) =
      (∑ T ∈ Y.powersetCard k, (proj1 Y k f T) ^ 2) +
      (∑ T ∈ Y.powersetCard k, (projGe2 Y k f T) ^ 2) := by
    simp_rw [hexp, sum_add_distrib, ← mul_sum, sum_proj1_mul_projGe2 Y k hk hy f]
    ring
  exact hsum

lemma expect_projGe2_sq_le_expect (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) (hlo : ∀ T ∈ Y.powersetCard k, 0 ≤ f T)
    (hhi : ∀ T ∈ Y.powersetCard k, f T ≤ 1) :
    expect Y k (fun T => (projGe2 Y k f T) ^ 2) ≤ expect Y k f := by
  have hpyth := expect_sub_mean_sq_eq Y k hk hy f
  have h1nonneg : 0 ≤ expect Y k (fun T => (proj1 Y k f T) ^ 2) := by
    unfold expect
    apply div_nonneg (sum_nonneg fun T _ => sq_nonneg _) (by positivity)
  have hvar : expect Y k (fun T => (f T - expect Y k f) ^ 2) =
      expect Y k (fun T => (f T) ^ 2) - (expect Y k f) ^ 2 := by
    unfold expect
    have hc : (Y.card.choose k : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k ≤ Y.card)).ne'
    have hsum : ∑ T ∈ Y.powersetCard k, (f T - (∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ)) ^ 2 =
        (∑ T ∈ Y.powersetCard k, (f T) ^ 2) -
          (∑ U ∈ Y.powersetCard k, f U) ^ 2 / (Y.card.choose k : ℚ) := by
      have hexp : ∀ T, (f T - (∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ)) ^ 2 =
          (f T) ^ 2 - 2 * ((∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ)) * f T +
          ((∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ)) ^ 2 := fun T => by ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        card_powersetCard, nsmul_eq_mul]
      field_simp [hc]; ring
    rw [hsum]
    field_simp [hc]
  have hsq : expect Y k (fun T => (f T) ^ 2) ≤ expect Y k f := by
    unfold expect
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro T hT
    have h0 := hlo T hT
    have h1 := hhi T hT
    nlinarith
  have hmu2 : 0 ≤ (expect Y k f) ^ 2 := sq_nonneg _
  linarith

end ProjectionProps

/- ## Private Real Spectral Proof via Containment Moments and `PosSemidef` -/

section RealSpectral

variable {α : Type*} [DecidableEq α]

private abbrev Row (Y : Finset α) (k : ℕ) := ↥(Y.powersetCard k)

private noncomputable def neighborsR (Y : Finset α) (k : ℕ) (f : Finset α → ℝ) (E : Finset α) : ℝ :=
  ∑ T ∈ Y.powersetCard k, if Disjoint E T then f T else 0

private noncomputable def momentR (Y : Finset α) (m : ℕ) (f : Finset α → ℝ) (D : Finset α) : ℝ :=
  ∑ X ∈ Y.powersetCard m, if D ⊆ X then f X else 0

private lemma count_pivot_rect (Y T D : Finset α) (r : ℕ)
    (hT : T ⊆ Y) (hD : D ⊆ Y) (hle : D.card ≤ r) (w : ℝ) :
    (∑ E ∈ Y.powersetCard r, if D ⊆ E then (if Disjoint E T then w else 0) else 0) =
      ((Y.card - T.card - D.card).choose (r - D.card) : ℝ) *
        (if Disjoint D T then 1 else 0) * w := by
  classical
  let P := (Y.powersetCard r).filter (fun E => D ⊆ E ∧ Disjoint E T)
  have eq : P = ((Y \ T).powersetCard r).filter (D ⊆ ·) := by
    ext E
    simp only [P, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨eb, ec⟩, de, dis⟩
      exact ⟨⟨fun x hx => mem_sdiff.mpr ⟨eb hx, fun ht => disjoint_left.mp dis hx ht⟩, ec⟩, de⟩
    · rintro ⟨⟨eb, ec⟩, de⟩
      exact ⟨⟨eb.trans sdiff_subset, ec⟩, de,
        disjoint_left.mpr fun x hx => (mem_sdiff.mp (eb hx)).2⟩
  have id (E : Finset α) : (if D ⊆ E then (if Disjoint E T then w else 0) else 0) =
      if D ⊆ E ∧ Disjoint E T then w else 0 := by split_ifs <;> tauto
  simp_rw [id]
  rw [← sum_filter]
  change (∑ _E ∈ P, w) = _
  rw [sum_const, nsmul_eq_mul, eq, neighbors_containing Y T D r hT hD hle]
  by_cases h : Disjoint D T <;> simp [h]

private lemma moment_neighbors_rect (Y D : Finset α) (k r : ℕ) (f : Finset α → ℝ)
    (hD : D ⊆ Y) (hle : D.card ≤ r) :
    momentR Y r (neighborsR Y k f) D =
      ((Y.card - k - D.card).choose (r - D.card) : ℝ) *
        ∑ A ∈ D.powerset, (-1 : ℝ) ^ A.card * momentR Y k f A := by
  classical
  have expand (T : Finset α) :
      (if Disjoint D T then (1 : ℝ) else 0) =
      ∑ A ∈ D.powerset, if A ⊆ T then (-1 : ℝ) ^ A.card else 0 :=
    avoidance D T
  unfold momentR neighborsR
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  have step : ∀ T ∈ Y.powersetCard k,
      (∑ E ∈ Y.powersetCard r, if D ⊆ E then if Disjoint E T then f T else 0 else 0) =
      ((Y.card - k - D.card).choose (r - D.card) : ℝ) *
        (if Disjoint D T then 1 else 0) * f T := by
    intro T hT
    have h := count_pivot_rect Y T D r (mem_powersetCard.mp hT).1 hD hle (f T)
    rwa [(mem_powersetCard.mp hT).2] at h
  rw [sum_congr rfl step]
  simp_rw [mul_assoc, ← mul_sum, expand, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases h : A ⊆ T <;> simp [h]

private lemma eigenvalue_of_zero_deg1 (Y : Finset α) (k r : ℕ) (hkr : k ≤ r)
    (f : Finset α → ℝ) (lam : ℝ)
    (nonzero : ∃ X ∈ Y.powersetCard k, f X ≠ 0)
    (m0 : momentR Y k f ∅ = 0)
    (m1 : ∀ i ∈ Y, momentR Y k f {i} = 0)
    (eigen : ∀ X ∈ Y.powersetCard k,
      neighborsR Y r (neighborsR Y k f) X = lam * f X) :
    2 ≤ k ∧ ∃ j, 2 ≤ j ∧ j ≤ k ∧
      lam = ((Y.card - r - j).choose (k - j) : ℝ) * ((Y.card - k - j).choose (r - j) : ℝ) := by
  classical
  let P (j : ℕ) := ∃ D ∈ Y.powersetCard j, momentR Y k f D ≠ 0
  have top : P k := by
    obtain ⟨X, hX, hf⟩ := nonzero
    refine ⟨X, hX, ?_⟩
    have eq : momentR Y k f X = f X := by
      unfold momentR
      rw [sum_eq_single X]
      · simp
      · intro U hU hne
        have : ¬ X ⊆ U := fun h => hne (eq_of_subset_of_card_le h
          (by rw [(mem_powersetCard.mp hX).2, (mem_powersetCard.mp hU).2])).symm
        simp [this]
      · simp [hX]
    rwa [eq]
  have ex : ∃ j, P j := ⟨k, top⟩
  let j := Nat.find ex
  obtain ⟨D, hD, live⟩ := Nat.find_spec ex
  have cardD : D.card = j := (mem_powersetCard.mp hD).2
  have subD : D ⊆ Y := (mem_powersetCard.mp hD).1
  have jlek : j ≤ k := Nat.find_min' ex top
  have jge2 : 2 ≤ j := by
    by_contra! hlt
    have h01 : j = 0 ∨ j = 1 := by omega
    rcases h01 with h0 | h1
    · have hDe : D = ∅ := card_eq_zero.mp (by omega)
      exact live (hDe ▸ m0)
    · obtain ⟨i, hi⟩ := card_eq_one.mp (by omega : D.card = 1)
      have hiY : i ∈ Y := subD (hi ▸ mem_singleton_self i)
      exact live (hi ▸ m1 i hiY)
  have hzero_lt : ∀ A ⊆ Y, A.card < j → momentR Y k f A = 0 := by
    intro A hAY hlt
    by_contra hne
    exact Nat.find_min ex hlt ⟨A, mem_powersetCard.mpr ⟨hAY, rfl⟩, hne⟩
  have hmid_lt : ∀ A ⊆ D, A.card < j → momentR Y r (neighborsR Y k f) A = 0 := by
    intro A hAD hlt
    rw [moment_neighbors_rect Y A k r f (hAD.trans subD) (by omega)]
    have hsum0 : ∑ C ∈ A.powerset, (-1 : ℝ) ^ C.card * momentR Y k f C = 0 := by
      apply sum_eq_zero
      intro C hC
      have hCA := mem_powerset.mp hC
      have hCcard : C.card < j := lt_of_le_of_lt (card_le_card hCA) hlt
      rw [hzero_lt C (hCA.trans (hAD.trans subD)) hCcard, mul_zero]
    rw [hsum0, mul_zero]
  have hmid_D : momentR Y r (neighborsR Y k f) D =
      ((Y.card - k - j).choose (r - j) : ℝ) * (-1 : ℝ) ^ j * momentR Y k f D := by
    rw [moment_neighbors_rect Y D k r f subD (by omega), cardD]
    have hcol : ∑ C ∈ D.powerset, (-1 : ℝ) ^ C.card * momentR Y k f C =
        (-1 : ℝ) ^ j * momentR Y k f D := by
      rw [sum_eq_single D]
      · rw [cardD]
      · intro C hC hne
        have hCD := mem_powerset.mp hC
        have hlt : C.card < j := cardD ▸ card_lt_card (ssubset_of_subset_of_ne hCD hne)
        rw [hzero_lt C (hCD.trans subD) hlt, mul_zero]
      · simp
    rw [hcol]; ring
  have houter := moment_neighbors_rect Y D r k (neighborsR Y k f) subD (by omega)
  have hscale : momentR Y k (neighborsR Y r (neighborsR Y k f)) D = lam * momentR Y k f D := by
    unfold momentR
    rw [mul_sum]
    exact sum_congr rfl fun X hX => by by_cases h : D ⊆ X <;> simp [h, eigen X hX]
  have hcol2 : ∑ A ∈ D.powerset, (-1 : ℝ) ^ A.card * momentR Y r (neighborsR Y k f) A =
      (-1 : ℝ) ^ j * momentR Y r (neighborsR Y k f) D := by
    rw [sum_eq_single D]
    · rw [cardD]
    · intro A hA hne
      have hAD := mem_powerset.mp hA
      have hlt : A.card < j := cardD ▸ card_lt_card (ssubset_of_subset_of_ne hAD hne)
      rw [hmid_lt A hAD hlt, mul_zero]
    · simp
  rw [hscale, hcol2, hmid_D, cardD] at houter
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  have hlam : lam * momentR Y k f D =
      ((Y.card - r - j).choose (k - j) : ℝ) * ((Y.card - k - j).choose (r - j) : ℝ) *
        momentR Y k f D := by
    calc lam * momentR Y k f D
        = ((Y.card - r - j).choose (k - j) : ℝ) *
            (((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
              ((Y.card - k - j).choose (r - j) : ℝ) * momentR Y k f D) := by
          linear_combination houter
      _ = _ := by rw [hsign]; ring
  exact ⟨by omega, j, jge2, jlek, mul_right_cancel₀ live hlam⟩

private noncomputable def twoStep (Y : Finset α) (k r : ℕ) (T U : Row Y k) : ℝ :=
  ∑ E ∈ Y.powersetCard r, if Disjoint T.val E ∧ Disjoint E U.val then (1 : ℝ) else 0

private lemma twoStep_mulVec (Y : Finset α) (k r : ℕ) (v : Row Y k → ℝ) (T : Row Y k) :
    (∑ U : Row Y k, twoStep Y k r T U * v U) =
      neighborsR Y r (neighborsR Y k
        (fun X => if hX : X ∈ Y.powersetCard k then v ⟨X, hX⟩ else 0)) T.val := by
  classical
  unfold twoStep neighborsR
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  rw [← sum_coe_sort (Y.powersetCard k)]
  by_cases hTE : Disjoint T.val E
  · simp only [hTE, true_and, if_true]
    apply sum_congr rfl
    intro U _
    simp only [U.property, dif_pos]
    by_cases hEU : Disjoint E U.val <;> simp [hEU]
  · simp only [hTE, false_and, if_false, zero_mul, sum_const_zero]

private lemma twoStep_quad (Y : Finset α) (k r : ℕ) (v : Row Y k → ℝ) :
    (∑ T : Row Y k, v T * ∑ U : Row Y k, twoStep Y k r T U * v U) =
      ∑ E ∈ Y.powersetCard r,
        (∑ T : Row Y k, if Disjoint E T.val then v T else 0) ^ 2 := by
  classical
  unfold twoStep
  have h1 : ∀ T : Row Y k, v T * ∑ U : Row Y k,
      (∑ E ∈ Y.powersetCard r, if Disjoint T.val E ∧ Disjoint E U.val then (1 : ℝ) else 0) * v U =
      ∑ E ∈ Y.powersetCard r,
        (if Disjoint E T.val then v T else 0) *
          (∑ U : Row Y k, if Disjoint E U.val then v U else 0) := by
    intro T
    simp_rw [sum_mul]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro E _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro U _
    have hc : Disjoint T.val E ↔ Disjoint E T.val := disjoint_comm
    by_cases h1 : Disjoint E T.val <;> by_cases h2 : Disjoint E U.val <;>
      simp [h1, h2, hc]
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  rw [← sum_mul, sq]

private noncomputable def gapMat (Y : Finset α) (k r : ℕ) : Matrix (Row Y k) (Row Y k) ℝ :=
  fun T U =>
    let s1 : ℝ := (sigma1Sq Y.card k r : ℝ)
    let s2 : ℝ := (sigma2Sq Y.card k r : ℝ)
    let N : ℝ := (Y.card.choose k : ℝ)
    let C2 : ℝ := ((Y.card - 2).choose (k - 1) : ℝ)
    let D1 : ℝ := ((Y.card - r).choose k : ℝ)
    let D2 : ℝ := ((Y.card - k).choose r : ℝ)
    (if T = U then s2 else 0) +
    (1 - s2) / N +
    (s1 - s2) / C2 * (((T.val ∩ U.val).card : ℝ) - (k : ℝ) ^ 2 / (Y.card : ℝ)) -
    twoStep Y k r T U / (D1 * D2)

private lemma gapMat_isHermitian (Y : Finset α) (k r : ℕ) :
    (gapMat Y k r).IsHermitian := by
  ext T U
  simp only [Matrix.conjTranspose_apply, star_trivial, gapMat, twoStep]
  have h1 : (U = T) ↔ (T = U) := eq_comm
  have h2 : U.val ∩ T.val = T.val ∩ U.val := inter_comm _ _
  have h3 : (∑ E ∈ Y.powersetCard r, if Disjoint U.val E ∧ Disjoint E T.val then (1 : ℝ) else 0) =
      ∑ E ∈ Y.powersetCard r, if Disjoint T.val E ∧ Disjoint E U.val then (1 : ℝ) else 0 := by
    apply sum_congr rfl
    intro E _
    have h1' : Disjoint U.val E ↔ Disjoint E U.val := disjoint_comm
    have h2' : Disjoint E T.val ↔ Disjoint T.val E := disjoint_comm
    simp only [h1', h2', and_comm]
  simp [h1, h2, h3]

private lemma sum_card_inter_mul (Y : Finset α) (k : ℕ) (v : Row Y k → ℝ) (T : Row Y k) :
    (∑ U : Row Y k, (((T.val ∩ U.val).card : ℝ) - (k : ℝ) ^ 2 / (Y.card : ℝ)) * v U) =
      ∑ i ∈ T.val,
        ((∑ U : Row Y k, if i ∈ U.val then v U else 0) -
          (k : ℝ) / (Y.card : ℝ) * ∑ U : Row Y k, v U) := by
  have hTc : (T.val.card : ℝ) = (k : ℝ) := by exact_mod_cast (mem_powersetCard.mp T.property).2
  have h1 : ∀ U : Row Y k, ((T.val ∩ U.val).card : ℝ) * v U =
      ∑ i ∈ T.val, if i ∈ U.val then v U else 0 := by
    intro U
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
  simp_rw [sub_mul, sum_sub_distrib, h1]
  rw [sum_comm, ← mul_sum, sum_const, nsmul_eq_mul, hTc]
  ring

private lemma gapMat_posSemidef (Y : Finset α) (k r : ℕ)
    (hk : 1 ≤ k) (hkr : k ≤ r) (hy : k + r + 1 ≤ Y.card) :
    (gapMat Y k r).PosSemidef := by
  classical
  have sym := gapMat_isHermitian Y k r
  apply sym.posSemidef_iff_eigenvalues_nonneg.mpr
  intro idx
  let mu := sym.eigenvalues idx
  let v : Row Y k → ℝ := ⇑(sym.eigenvectorBasis idx)
  have vne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (sym.eigenvectorBasis.orthonormal.ne_zero idx)
  let s1 : ℝ := (sigma1Sq Y.card k r : ℝ)
  let s2 : ℝ := (sigma2Sq Y.card k r : ℝ)
  let N : ℝ := (Y.card.choose k : ℝ)
  let C2 : ℝ := ((Y.card - 2).choose (k - 1) : ℝ)
  let D1 : ℝ := ((Y.card - r).choose k : ℝ)
  let D2 : ℝ := ((Y.card - k).choose r : ℝ)
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast Nat.choose_pos (by omega : k ≤ Y.card)
  have hC2pos : 0 < C2 := by dsimp only [C2]; exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ Y.card - 2)
  have hD1pos : 0 < D1 := by dsimp only [D1]; exact_mod_cast Nat.choose_pos (by omega : k ≤ Y.card - r)
  have hD2pos : 0 < D2 := by dsimp only [D2]; exact_mod_cast Nat.choose_pos (by omega : r ≤ Y.card - k)
  have hypos : (0 : ℝ) < Y.card := by exact_mod_cast (show 0 < Y.card by omega)
  let f : Finset α → ℝ := fun X => if hX : X ∈ Y.powersetCard k then v ⟨X, hX⟩ else 0
  have hf_val (X : Row Y k) : f X.val = v X := by simp only [f, dif_pos X.property]
  let a : α → ℝ := fun i =>
    ((∑ U : Row Y k, if i ∈ U.val then v U else 0) -
      (k : ℝ) / (Y.card : ℝ) * ∑ U : Row Y k, v U) / C2
  have ha_sum : ∑ i ∈ Y, a i = 0 := by
    unfold a
    rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hdeg : (∑ i ∈ Y, ∑ U : Row Y k, if i ∈ U.val then v U else 0) =
        (k : ℝ) * ∑ U : Row Y k, v U := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro U _
      rw [← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powersetCard.mp U.property).1, sum_const, nsmul_eq_mul,
        (mem_powersetCard.mp U.property).2]
    rw [hdeg]
    have hyne : (Y.card : ℝ) ≠ 0 := hypos.ne'
    have : (k : ℝ) * (∑ U : Row Y k, v U) -
        (Y.card : ℝ) * ((k : ℝ) / (Y.card : ℝ) * ∑ U : Row Y k, v U) = 0 := by
      field_simp [hyne]; ring
    rw [this, zero_div]
  have eigen (T : Row Y k) :
      s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
      (s1 - s2) * (∑ i ∈ T.val, a i) -
      neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) = mu * v T := by
    have h := congrFun (sym.mulVec_eigenvectorBasis idx) T
    change (∑ U : Row Y k, gapMat Y k r T U * v U) = mu * v T at h
    have expand : (∑ U : Row Y k, gapMat Y k r T U * v U) =
        s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
        (s1 - s2) * (∑ i ∈ T.val, a i) -
        neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) := by
      unfold gapMat
      simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, zero_mul]
      have h1 : (∑ U : Row Y k, if T = U then s2 * v U else 0) = s2 * v T := by simp
      have h2 : (∑ U : Row Y k, (1 - s2) / N * v U) = (1 - s2) / N * ∑ U : Row Y k, v U := by
        rw [← mul_sum]
      have h3 : (∑ U : Row Y k,
          (s1 - s2) / C2 * (((T.val ∩ U.val).card : ℝ) - (k : ℝ) ^ 2 / (Y.card : ℝ)) * v U) =
          (s1 - s2) * ∑ i ∈ T.val, a i := by
        simp_rw [mul_assoc, ← mul_sum, sum_card_inter_mul]
        unfold a
        rw [← sum_div]; ring
      have h4 : (∑ U : Row Y k, twoStep Y k r T U / (D1 * D2) * v U) =
          neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) := by
        simp_rw [div_mul_eq_mul_div, ← sum_div]
        rw [twoStep_mulVec]
      dsimp only [s1, s2, N, C2, D1, D2] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]; ring
    linarith
  by_contra! hneg
  change mu < 0 at hneg
  -- Step 1: Sum eigen over all T to show ∑ v = 0
  have hsum_all := sum_congr (s₁ := (univ : Finset (Row Y k))) rfl (fun T _ => eigen T)
  have hcardRow : ((univ : Finset (Row Y k)).card : ℝ) = N := by
    simp only [card_univ, Fintype.card_coe, card_powersetCard, N]
  have hsum_lin : (∑ T : Row Y k, ∑ i ∈ T.val, a i) = 0 := by
    rw [sum_coe_sort (Y.powersetCard k) (fun T => ∑ i ∈ T, a i)]
    exact sum_linear_eq_zero Y k hk a ha_sum
  have hsum_two : (∑ T : Row Y k, neighborsR Y r (neighborsR Y k f) T.val) =
      D1 * D2 * ∑ U : Row Y k, v U := by
    rw [sum_coe_sort (Y.powersetCard k) (fun T => neighborsR Y r (neighborsR Y k f) T)]
    have hm := moment_neighbors_rect Y ∅ r k (neighborsR Y k f) (empty_subset Y) (by simp)
    have hm1 := moment_neighbors_rect Y ∅ k r f (empty_subset Y) (by simp)
    simp only [momentR, empty_subset, if_true, card_empty, Nat.sub_zero, powerset_empty,
      sum_singleton, pow_zero, one_mul] at hm hm1
    rw [hm, hm1]
    have hvsum : ∑ X ∈ Y.powersetCard k, f X = ∑ U : Row Y k, v U := by
      rw [← sum_coe_sort]; exact sum_congr rfl fun U _ => hf_val U
    rw [hvsum]
    dsimp [D1, D2]; ring
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    hcardRow, hsum_lin, ← sum_div, hsum_two] at hsum_all
  have hD12ne : D1 * D2 ≠ 0 := (mul_pos hD1pos hD2pos).ne'
  have hNne : N ≠ 0 := hNpos.ne'
  have hmu_sum : mu * (∑ T : Row Y k, v T) = 0 := by
    have hlhs : s2 * (∑ T : Row Y k, v T) + N * ((1 - s2) / N * ∑ U : Row Y k, v U) +
        (s1 - s2) * 0 - D1 * D2 * (∑ U : Row Y k, v U) / (D1 * D2) = 0 := by
      field_simp [hNne, hD12ne]; ring
    linarith
  have hsum0 : ∑ T : Row Y k, v T = 0 :=
    (mul_eq_zero.mp hmu_sum).resolve_left hneg.ne
  have hm0 : momentR Y k f ∅ = 0 := by
    unfold momentR
    simp only [empty_subset, if_true]
    rw [← sum_coe_sort]
    simpa only [hf_val] using hsum0
  -- Step 2: Sum eigen over T ∋ i for each i ∈ Y to show m_i = 0
  have hm1 : ∀ i ∈ Y, momentR Y k f {i} = 0 := by
    intro i hi
    have hsi := sum_congr (s₁ := (univ : Finset (Row Y k))) rfl
      (fun T _ => show (if i ∈ T.val then
          s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
          (s1 - s2) * (∑ j ∈ T.val, a j) -
          neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
          (if i ∈ T.val then mu * v T else 0) by rw [eigen T])
    have hmi_eq : (∑ T : Row Y k, if i ∈ T.val then v T else 0) = momentR Y k f {i} := by
      unfold momentR
      have hrew : (∑ T : Row Y k, if i ∈ T.val then v T else 0) =
          ∑ T : Row Y k, if ({i} : Finset α) ⊆ T.val then f T.val else 0 := by
        apply sum_congr rfl; intro T _; simp only [singleton_subset_iff, hf_val]
      rw [hrew, sum_coe_sort (Y.powersetCard k) (fun X => if ({i} : Finset α) ⊆ X then f X else 0)]
    have h1 : (∑ T : Row Y k, if i ∈ T.val then s2 * v T else 0) = s2 * momentR Y k f {i} := by
      rw [← hmi_eq, mul_sum]; apply sum_congr rfl; intro T _; split_ifs <;> ring
    have h2 : (∑ T : Row Y k, if i ∈ T.val then (s1 - s2) * (∑ j ∈ T.val, a j) else 0) =
        (s1 - s2) * momentR Y k f {i} := by
      have hlin := sum_mem_linear Y k hk (by omega) a ha_sum i hi
      rw [← sum_coe_sort] at hlin
      have hC2ne : C2 ≠ 0 := hC2pos.ne'
      have ha_eq : C2 * a i = momentR Y k f {i} := by
        dsimp only [a]; rw [hsum0, mul_zero, sub_zero, hmi_eq]; field_simp [hC2ne]
      calc (∑ T : Row Y k, if i ∈ T.val then (s1 - s2) * (∑ j ∈ T.val, a j) else 0)
          = (s1 - s2) * (∑ T : Row Y k, if i ∈ T.val then ∑ j ∈ T.val, a j else 0) := by
            rw [mul_sum]; apply sum_congr rfl; intro T _; split_ifs <;> ring
        _ = (s1 - s2) * (C2 * a i) := by rw [hlin]
        _ = (s1 - s2) * momentR Y k f {i} := by rw [ha_eq]
    have h3 : (∑ T : Row Y k, if i ∈ T.val then
          neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
        s1 * momentR Y k f {i} := by
      have hsub : (∑ T : Row Y k, if i ∈ T.val then
            neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
          momentR Y k (neighborsR Y r (neighborsR Y k f)) {i} / (D1 * D2) := by
        unfold momentR
        rw [sum_div]
        have hrew : (∑ T : Row Y k, if i ∈ T.val then
              neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
            ∑ T : Row Y k, (if ({i} : Finset α) ⊆ T.val then
              neighborsR Y r (neighborsR Y k f) T.val else 0) / (D1 * D2) := by
          apply sum_congr rfl; intro T _; simp only [singleton_subset_iff]; split_ifs <;> simp
        rw [hrew, sum_coe_sort (Y.powersetCard k)
          (fun X => (if ({i} : Finset α) ⊆ X then neighborsR Y r (neighborsR Y k f) X else 0) / (D1 * D2))]
      rw [hsub]
      have houter := moment_neighbors_rect Y {i} r k (neighborsR Y k f)
        (singleton_subset_iff.mpr hi) (by simpa using hk)
      have hinner0 := moment_neighbors_rect Y ∅ k r f (empty_subset Y) (by simp)
      have hinner1 := moment_neighbors_rect Y {i} k r f
        (singleton_subset_iff.mpr hi) (by simp; omega)
      simp only [card_empty, Nat.sub_zero, powerset_empty, sum_singleton, pow_zero,
        hm0, mul_zero] at hinner0
      have hpow : ({i} : Finset α).powerset = {∅, {i}} := by
        ext A; simp only [mem_powerset, subset_singleton_iff, mem_insert, mem_singleton]
      rw [hpow, sum_pair (singleton_ne_empty i).symm] at houter hinner1
      simp only [card_empty, pow_zero, card_singleton, pow_one,
        hm0, hinner0, mul_zero, zero_add] at houter hinner1
      rw [houter, hinner1]
      have hrat1 := choose_pred_eq_mul_div (R := ℝ) (Y.card - r) k hk (by omega)
      have hrat2 := choose_pred_eq_mul_div (R := ℝ) (Y.card - k) r (by omega) (by omega)
      have hs1_eq : (((Y.card - r - 1).choose (k - 1) : ℝ) *
          ((Y.card - k - 1).choose (r - 1) : ℝ)) / (D1 * D2) = s1 := by
        calc (((Y.card - r - 1).choose (k - 1) : ℝ) * ((Y.card - k - 1).choose (r - 1) : ℝ)) /
              (D1 * D2)
            = (((Y.card - r - 1).choose (k - 1) : ℝ) / D1) *
              (((Y.card - k - 1).choose (r - 1) : ℝ) / D2) := by ring
          _ = ((k : ℝ) / ((Y.card - r : ℕ) : ℝ)) * ((r : ℝ) / ((Y.card - k : ℕ) : ℝ)) := by
              dsimp [D1, D2]; rw [hrat1, hrat2]
          _ = s1 := by dsimp [s1, sigma1Sq]; push_cast; ring
      calc ((Y.card - r - 1).choose (k - 1) : ℝ) *
            ((-1 : ℝ) * (((Y.card - k - 1).choose (r - 1) : ℝ) *
              ((-1 : ℝ) * momentR Y k f {i}))) / (D1 * D2)
          = ((((Y.card - r - 1).choose (k - 1) : ℝ) *
              ((Y.card - k - 1).choose (r - 1) : ℝ)) / (D1 * D2)) * momentR Y k f {i} := by ring
        _ = s1 * momentR Y k f {i} := by rw [hs1_eq]
    have h4 : (∑ T : Row Y k, if i ∈ T.val then mu * v T else 0) = mu * momentR Y k f {i} := by
      rw [← hmi_eq, mul_sum]; apply sum_congr rfl; intro T _; split_ifs <;> ring
    have hlhs : (∑ T : Row Y k, if i ∈ T.val then
          s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
          (s1 - s2) * (∑ j ∈ T.val, a j) -
          neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
        s2 * momentR Y k f {i} + (s1 - s2) * momentR Y k f {i} - s1 * momentR Y k f {i} := by
      have hsplit : ∀ T : Row Y k, (if i ∈ T.val then
            s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
            (s1 - s2) * (∑ j ∈ T.val, a j) -
            neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
          (if i ∈ T.val then s2 * v T else 0) +
          (if i ∈ T.val then (s1 - s2) * (∑ j ∈ T.val, a j) else 0) -
          (if i ∈ T.val then neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) := by
        intro T; rw [hsum0]; split_ifs <;> ring
      simp_rw [hsplit, sum_sub_distrib, sum_add_distrib]
      rw [h1, h2, h3]
    rw [hlhs, h4] at hsi
    have hmu1 : mu * momentR Y k f {i} = 0 := by linarith
    exact (mul_eq_zero.mp hmu1).resolve_left hneg.ne
  -- Step 3: Now a = 0 and ∑ v = 0, so f is an eigenfunction of K_mat with eigenvalue (s2 - mu) * D1 * D2
  have ha0 : ∀ i ∈ Y, a i = 0 := by
    intro i hi
    unfold a
    have hmi : (∑ U : Row Y k, if i ∈ U.val then v U else 0) = 0 := by
      have := hm1 i hi
      unfold momentR at this
      rw [← sum_coe_sort] at this
      simpa only [singleton_subset_iff, hf_val] using this
    rw [hmi, hsum0]; simp
  have heig : ∀ X ∈ Y.powersetCard k,
      neighborsR Y r (neighborsR Y k f) X = ((s2 - mu) * (D1 * D2)) * f X := by
    intro X hX
    let T : Row Y k := ⟨X, hX⟩
    have hT := eigen T
    have hlin0 : ∑ i ∈ T.val, a i = 0 :=
      sum_eq_zero fun i hi => ha0 i ((mem_powersetCard.mp hX).1 hi)
    rw [hsum0, mul_zero, add_zero, hlin0, mul_zero, add_zero] at hT
    have hfv : f X = v T := hf_val T
    rw [hfv]
    have : neighborsR Y r (neighborsR Y k f) X / (D1 * D2) = (s2 - mu) * v T := by
      change neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) = _
      linarith
    field_simp [hD12ne] at this ⊢
    linarith
  have hnz : ∃ X ∈ Y.powersetCard k, f X ≠ 0 := by
    obtain ⟨T, hT⟩ := Function.ne_iff.mp vne
    exact ⟨T.val, T.property, (hf_val T).symm ▸ hT⟩
  obtain ⟨hk2, j, hj2, hjk, hlam⟩ :=
    eigenvalue_of_zero_deg1 Y k r hkr f ((s2 - mu) * (D1 * D2)) hnz hm0 hm1 heig
  have hle1 : (Y.card - r - j).choose (k - j) ≤ (Y.card - r - 2).choose (k - 2) := by
    have h := choose_sub_le_choose (Y.card - r - 2) (k - 2) (j - 2) (by omega) (by omega)
    rwa [show Y.card - r - 2 - (j - 2) = Y.card - r - j by omega,
      show k - 2 - (j - 2) = k - j by omega] at h
  have hle2 : (Y.card - k - j).choose (r - j) ≤ (Y.card - k - 2).choose (r - 2) := by
    have h := choose_sub_le_choose (Y.card - k - 2) (r - 2) (j - 2) (by omega) (by omega)
    rwa [show Y.card - k - 2 - (j - 2) = Y.card - k - j by omega,
      show r - 2 - (j - 2) = r - j by omega] at h
  have hprod : ((Y.card - r - j).choose (k - j) : ℝ) * ((Y.card - k - j).choose (r - j) : ℝ) ≤
      ((Y.card - r - 2).choose (k - 2) : ℝ) * ((Y.card - k - 2).choose (r - 2) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hle1 hle2
  have hs2_eq : (((Y.card - r - 2).choose (k - 2) : ℝ) *
      ((Y.card - k - 2).choose (r - 2) : ℝ)) = s2 * (D1 * D2) := by
    have hr1 := choose_pred2_eq_mul_div (R := ℝ) (Y.card - r) k hk2 (by omega)
    have hr2 := choose_pred2_eq_mul_div (R := ℝ) (Y.card - k) r (by omega) (by omega)
    have hrat : (((Y.card - r - 2).choose (k - 2) : ℝ) *
        ((Y.card - k - 2).choose (r - 2) : ℝ)) / (D1 * D2) = s2 := by
      calc (((Y.card - r - 2).choose (k - 2) : ℝ) * ((Y.card - k - 2).choose (r - 2) : ℝ)) /
            (D1 * D2)
          = (((Y.card - r - 2).choose (k - 2) : ℝ) / D1) *
            (((Y.card - k - 2).choose (r - 2) : ℝ) / D2) := by ring
        _ = (((k * (k - 1) : ℕ) : ℝ) / (((Y.card - r) * (Y.card - r - 1) : ℕ) : ℝ)) *
            (((r * (r - 1) : ℕ) : ℝ) / (((Y.card - k) * (Y.card - k - 1) : ℕ) : ℝ)) := by
            dsimp [D1, D2]; rw [hr1, hr2]
        _ = s2 := by dsimp [s2, sigma2Sq]; push_cast; ring
    field_simp [hD12ne] at hrat ⊢
    linarith
  have hbound : (s2 - mu) * (D1 * D2) ≤ s2 * (D1 * D2) := by
    linarith [hlam, hprod, hs2_eq]
  have hD12pos : 0 < D1 * D2 := mul_pos hD1pos hD2pos
  nlinarith

/-- Main bipartite singular-value inequality over `ℚ`:
for any `f : Finset α → ℚ` on `Y.powersetCard k`,
`E_r[(B (f - μ))^2] ≤ σ₁² E_k[(f^{=1})^2] + σ₂² E_k[(f^{≥2})^2]`. -/
theorem bipartite_spectral_bound (Y : Finset α) (k r : ℕ)
    (hk : 1 ≤ k) (hkr : k ≤ r) (hy : k + r + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    expect Y r (fun E => (bipartiteOp Y k r (fun T => f T - expect Y k f) E) ^ 2) ≤
      sigma1Sq Y.card k r * expect Y k (fun T => (proj1 Y k f T) ^ 2) +
      sigma2Sq Y.card k r * expect Y k (fun T => (projGe2 Y k f T) ^ 2) := by
  classical
  let g : Finset α → ℚ := fun T => f T - expect Y k f
  have hNposNat : 0 < Y.card.choose k := Nat.choose_pos (by omega : k ≤ Y.card)
  have hMposNat : 0 < Y.card.choose r := Nat.choose_pos (by omega : r ≤ Y.card)
  have hC2posNat : 0 < (Y.card - 2).choose (k - 1) := Nat.choose_pos (by omega : k - 1 ≤ Y.card - 2)
  have hD1posNat : 0 < (Y.card - r).choose k := Nat.choose_pos (by omega : k ≤ Y.card - r)
  have hD2posNat : 0 < (Y.card - k).choose r := Nat.choose_pos (by omega : r ≤ Y.card - k)
  have hsum_g : ∑ T ∈ Y.powersetCard k, g T = 0 := by
    dsimp [g]
    rw [sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul]
    unfold expect
    have hc : (Y.card.choose k : ℚ) ≠ 0 := by exact_mod_cast hNposNat.ne'
    field_simp [hc]; ring
  have hcoeff_g : ∀ i ∈ Y,
      (∑ U ∈ Y.powersetCard k, if i ∈ U then g U else 0) =
      ((Y.card - 2).choose (k - 1) : ℚ) * level1Coeff Y k f i := by
    intro i hi
    unfold level1Coeff
    have hC2ne : ((Y.card - 2).choose (k - 1) : ℚ) ≠ 0 := by exact_mod_cast hC2posNat.ne'
    have hconst : (∑ U ∈ Y.powersetCard k, if i ∈ U then expect Y k f else 0) =
        (k : ℚ) / (Y.card : ℚ) * ∑ U ∈ Y.powersetCard k, f U := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_mem_powersetCard Y k i hi hk]
      unfold expect
      have hrat := choose_pred_eq_mul_div (R := ℚ) Y.card k hk (by omega)
      calc ((Y.card - 1).choose (k - 1) : ℚ) *
            ((∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ))
          = (((Y.card - 1).choose (k - 1) : ℚ) / (Y.card.choose k : ℚ)) *
              (∑ U ∈ Y.powersetCard k, f U) := by ring
        _ = (k : ℚ) / (Y.card : ℚ) * (∑ U ∈ Y.powersetCard k, f U) := by rw [hrat]
    have hsplit : (∑ U ∈ Y.powersetCard k, if i ∈ U then g U else 0) =
        (∑ U ∈ Y.powersetCard k, if i ∈ U then f U else 0) -
        (∑ U ∈ Y.powersetCard k, if i ∈ U then expect Y k f else 0) := by
      dsimp [g]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro U _; split_ifs <;> ring
    rw [hsplit, hconst]
    field_simp [hC2ne]
  let v : Row Y k → ℝ := fun T => (g T.val : ℝ)
  have hpsd := (gapMat_posSemidef Y k r hk hkr hy).dotProduct_mulVec_nonneg v
  have hvsum : ∑ U : Row Y k, v U = 0 := by
    dsimp only [v]
    rw [sum_coe_sort (Y.powersetCard k) (fun T => (g T : ℝ)), ← Rat.cast_sum, hsum_g, Rat.cast_zero]
  let s1 : ℝ := (sigma1Sq Y.card k r : ℝ)
  let s2 : ℝ := (sigma2Sq Y.card k r : ℝ)
  let N : ℝ := (Y.card.choose k : ℝ)
  let M : ℝ := (Y.card.choose r : ℝ)
  let C2 : ℝ := ((Y.card - 2).choose (k - 1) : ℝ)
  let D1 : ℝ := ((Y.card - r).choose k : ℝ)
  let D2 : ℝ := ((Y.card - k).choose r : ℝ)
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast hNposNat
  have hMpos : 0 < M := by dsimp only [M]; exact_mod_cast hMposNat
  have hC2ne : C2 ≠ 0 := by dsimp only [C2]; exact_mod_cast hC2posNat.ne'
  have hD1ne : D1 ≠ 0 := by dsimp only [D1]; exact_mod_cast hD1posNat.ne'
  have hD2ne : D2 ≠ 0 := by dsimp only [D2]; exact_mod_cast hD2posNat.ne'
  have hmulVec (T : Row Y k) :
      (gapMat Y k r *ᵥ v) T =
      s2 * v T + (s1 - s2) * (proj1 Y k f T.val : ℝ) -
      (∑ U : Row Y k, twoStep Y k r T U * v U) / (D1 * D2) := by
    change (∑ U : Row Y k, gapMat Y k r T U * v U) = _
    unfold gapMat
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, zero_mul]
    have h1 : (∑ U : Row Y k, if T = U then s2 * v U else 0) = s2 * v T := by simp
    have h2 : (∑ U : Row Y k, (1 - s2) / N * v U) = 0 := by
      rw [← mul_sum, hvsum, mul_zero]
    have h3 : (∑ U : Row Y k,
        (s1 - s2) / C2 * (((T.val ∩ U.val).card : ℝ) - (k : ℝ) ^ 2 / (Y.card : ℝ)) * v U) =
        (s1 - s2) * (proj1 Y k f T.val : ℝ) := by
      simp_rw [mul_assoc, ← mul_sum, sum_card_inter_mul, hvsum, mul_zero, sub_zero]
      have hproj : (∑ i ∈ T.val, ∑ U : Row Y k, if i ∈ U.val then v U else 0) =
          C2 * (proj1 Y k f T.val : ℝ) := by
        unfold proj1
        rw [Rat.cast_sum, mul_sum]
        apply sum_congr rfl
        intro i hi
        have hiY : i ∈ Y := (mem_powersetCard.mp T.property).1 hi
        have hmi : (∑ U : Row Y k, if i ∈ U.val then v U else 0) =
            ((∑ U ∈ Y.powersetCard k, if i ∈ U then g U else 0 : ℚ) : ℝ) := by
          dsimp only [v]
          rw [sum_coe_sort (Y.powersetCard k) (fun U => if i ∈ U then (g U : ℝ) else 0),
            Rat.cast_sum]
          apply sum_congr rfl; intro U _; split_ifs <;> simp
        rw [hmi, hcoeff_g i hiY, Rat.cast_mul]
        push_cast; rfl
      rw [hproj]
      field_simp [hC2ne]
    have h4 : (∑ U : Row Y k, twoStep Y k r T U / (D1 * D2) * v U) =
        (∑ U : Row Y k, twoStep Y k r T U * v U) / (D1 * D2) := by
      simp_rw [div_mul_eq_mul_div, ← sum_div]
    dsimp only [s1, s2, N, C2, D1, D2] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]; ring
  have hquad : star v ⬝ᵥ (gapMat Y k r *ᵥ v) =
      s2 * (∑ T : Row Y k, (v T) ^ 2) +
      (s1 - s2) * (∑ T : Row Y k, v T * (proj1 Y k f T.val : ℝ)) -
      (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (D1 / D2) := by
    change (∑ T : Row Y k, (star v) T * (gapMat Y k r *ᵥ v) T) = _
    simp only [Pi.star_apply, star_trivial, hmulVec]
    have hterm : ∀ T : Row Y k,
        v T * (s2 * v T + (s1 - s2) * (proj1 Y k f T.val : ℝ) -
          (∑ U : Row Y k, twoStep Y k r T U * v U) / (D1 * D2)) =
        s2 * (v T) ^ 2 + (s1 - s2) * (v T * (proj1 Y k f T.val : ℝ)) -
        (v T * ∑ U : Row Y k, twoStep Y k r T U * v U) / (D1 * D2) := fun T => by ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div]
    congr 1
    rw [twoStep_quad]
    have hB : ∀ E ∈ Y.powersetCard r,
        (∑ T : Row Y k, if Disjoint E T.val then v T else 0) ^ 2 =
        D1 ^ 2 * (bipartiteOp Y k r g E : ℝ) ^ 2 := by
      intro E _
      have hsumE : (∑ T : Row Y k, if Disjoint E T.val then v T else 0) =
          D1 * (bipartiteOp Y k r g E : ℝ) := by
        unfold bipartiteOp
        rw [Rat.cast_div, Rat.cast_sum]
        have hsum_eq : (∑ T : Row Y k, if Disjoint E T.val then v T else 0) =
            ∑ T ∈ Y.powersetCard k, ((if Disjoint E T then g T else 0 : ℚ) : ℝ) := by
          dsimp only [v]
          rw [sum_coe_sort (Y.powersetCard k) (fun T => if Disjoint E T then (g T : ℝ) else 0)]
          apply sum_congr rfl; intro T _; split_ifs <;> simp
        rw [hsum_eq]
        have hD1_eq : (((Y.card - r).choose k : ℚ) : ℝ) = D1 := by dsimp [D1]; push_cast; rfl
        rw [hD1_eq]
        field_simp [hD1ne]
      rw [hsumE]; ring
    rw [sum_congr rfl hB, ← mul_sum]
    field_simp [hD1ne, hD2ne]
  rw [hquad] at hpsd
  have hv_p1 : (∑ T : Row Y k, v T * (proj1 Y k f T.val : ℝ)) =
      ∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ) := by
    have hq : ∑ T ∈ Y.powersetCard k, g T * proj1 Y k f T =
        ∑ T ∈ Y.powersetCard k, (proj1 Y k f T) ^ 2 := by
      have hm := expect_mul_proj1 Y k hk (by omega) f
      unfold expect at hm
      have hNneQ : (Y.card.choose k : ℚ) ≠ 0 := by exact_mod_cast hNposNat.ne'
      have hfq : ∑ T ∈ Y.powersetCard k, f T * proj1 Y k f T =
          ∑ T ∈ Y.powersetCard k, (proj1 Y k f T) ^ 2 := by
        exact (div_left_inj' hNneQ).mp hm
      have hdiff : ∑ T ∈ Y.powersetCard k, g T * proj1 Y k f T =
          (∑ T ∈ Y.powersetCard k, f T * proj1 Y k f T) -
          expect Y k f * ∑ T ∈ Y.powersetCard k, proj1 Y k f T := by
        dsimp [g]; simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum]
      rw [hdiff, sum_proj1_eq_zero Y k hk (by omega) f, mul_zero, sub_zero, hfq]
    dsimp only [v]
    rw [sum_coe_sort (Y.powersetCard k) (fun T => (g T : ℝ) * (proj1 Y k f T : ℝ))]
    have h1 : (∑ T ∈ Y.powersetCard k, (g T : ℝ) * (proj1 Y k f T : ℝ)) =
        ((∑ T ∈ Y.powersetCard k, g T * proj1 Y k f T : ℚ) : ℝ) := by
      rw [Rat.cast_sum]; apply sum_congr rfl; intro T _; push_cast; rfl
    rw [h1, hq, Rat.cast_sum]
    apply sum_congr rfl; intro T _; push_cast; rfl
  have hv_sq : (∑ T : Row Y k, (v T) ^ 2) =
      (∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ)) +
      (∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T) ^ 2 : ℝ)) := by
    have hpyth := expect_sub_mean_sq_eq Y k hk (by omega) f
    unfold expect at hpyth
    have hNneQ : (Y.card.choose k : ℚ) ≠ 0 := by exact_mod_cast hNposNat.ne'
    have hq : ∑ T ∈ Y.powersetCard k, (g T) ^ 2 =
        (∑ T ∈ Y.powersetCard k, (proj1 Y k f T) ^ 2) +
        (∑ T ∈ Y.powersetCard k, (projGe2 Y k f T) ^ 2) := by
      rw [← add_div] at hpyth
      exact (div_left_inj' hNneQ).mp hpyth
    dsimp only [v]
    rw [sum_coe_sort (Y.powersetCard k) (fun T => (g T : ℝ) ^ 2)]
    have h1 : (∑ T ∈ Y.powersetCard k, (g T : ℝ) ^ 2) =
        ((∑ T ∈ Y.powersetCard k, (g T) ^ 2 : ℚ) : ℝ) := by
      rw [Rat.cast_sum]; apply sum_congr rfl; intro T _; push_cast; rfl
    rw [h1, hq, Rat.cast_add, Rat.cast_sum, Rat.cast_sum]
    congr 1 <;> (apply sum_congr rfl; intro T _; push_cast; rfl)
  rw [hv_p1, hv_sq] at hpsd
  have hreal_sum :
      (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (D1 / D2) ≤
      s1 * (∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ)) +
      s2 * (∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T) ^ 2 : ℝ)) := by
    linarith
  have hdivN := div_le_div_of_nonneg_right hreal_sum hNpos.le
  have hcomm : N * D2 = M * D1 := by
    dsimp [N, M, D1, D2]
    exact_mod_cast choose_mul_choose_comm Y.card k r (by omega)
  have hlhs_eq :
      (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (D1 / D2) / N =
      (expect Y r (fun E => (bipartiteOp Y k r g E) ^ 2) : ℝ) := by
    unfold expect
    rw [Rat.cast_div, Rat.cast_sum]
    have hM_eq : ((Y.card.choose r : ℚ) : ℝ) = M := by dsimp [M]; push_cast; rfl
    rw [hM_eq]
    have hsum_eq : (∑ E ∈ Y.powersetCard r, ((bipartiteOp Y k r g E ^ 2 : ℚ) : ℝ)) =
        ∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2 := by
      apply sum_congr rfl; intro E _; push_cast; rfl
    rw [hsum_eq]
    have hNne : N ≠ 0 := hNpos.ne'
    have hMne : M ≠ 0 := hMpos.ne'
    have hratio : (D1 / D2) / N = 1 / M := by
      field_simp [hD2ne, hNne, hMne]
      linarith [hcomm]
    calc (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (D1 / D2) / N
        = (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * ((D1 / D2) / N) := by ring
      _ = (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (1 / M) := by rw [hratio]
      _ = (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) / M := by ring
  have hrhs_eq :
      (s1 * (∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ)) +
       s2 * (∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T) ^ 2 : ℝ))) / N =
      ((sigma1Sq Y.card k r * expect Y k (fun T => (proj1 Y k f T) ^ 2) +
        sigma2Sq Y.card k r * expect Y k (fun T => (projGe2 Y k f T) ^ 2) : ℚ) : ℝ) := by
    unfold expect
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_div,
      Rat.cast_sum, Rat.cast_sum]
    have hN_eq : ((Y.card.choose k : ℚ) : ℝ) = N := by dsimp [N]; push_cast; rfl
    rw [hN_eq]
    have hs1 : (∑ T ∈ Y.powersetCard k, ((proj1 Y k f T ^ 2 : ℚ) : ℝ)) =
        ∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ) := by
      apply sum_congr rfl; intro T _; push_cast; rfl
    have hs2 : (∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T ^ 2 : ℚ) : ℝ)) =
        ∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T) ^ 2 : ℝ) := by
      apply sum_congr rfl; intro T _; push_cast; rfl
    rw [hs1, hs2]
    dsimp [s1, s2]; ring
  rw [hlhs_eq, hrhs_eq] at hdivN
  exact_mod_cast hdivN

end RealSpectral

end Erdos1020.Neon.StarSpectralLean

namespace Erdos1020.Neon.StarSpectralLean

open Finset

section FallingRatios

/-- Falling-factorial expectation probabilities `q_j = (k)_j / (y)_j` for `j = 1, 2, 3, 4`. -/
def q1 (y k : ℕ) : ℚ := (k : ℚ) / (y : ℚ)

def q2 (y k : ℕ) : ℚ :=
  ((k * (k - 1) : ℕ) : ℚ) / ((y * (y - 1) : ℕ) : ℚ)

def q3 (y k : ℕ) : ℚ :=
  ((k * (k - 1) * (k - 2) : ℕ) : ℚ) / ((y * (y - 1) * (y - 2) : ℕ) : ℚ)

def q4 (y k : ℕ) : ℚ :=
  ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℚ) /
    ((y * (y - 1) * (y - 2) * (y - 3) : ℕ) : ℚ)

lemma q1_nonneg (y k : ℕ) : 0 ≤ q1 y k := by unfold q1; positivity
lemma q2_nonneg (y k : ℕ) : 0 ≤ q2 y k := by unfold q2; positivity
lemma q3_nonneg (y k : ℕ) : 0 ≤ q3 y k := by unfold q3; positivity
lemma q4_nonneg (y k : ℕ) : 0 ≤ q4 y k := by unfold q4; positivity

lemma q1_le_one_third (y k : ℕ) (hy : 3 * k ≤ y) : q1 y k ≤ 1 / 3 := by
  unfold q1
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hypos : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
    rw [div_le_div_iff₀ hypos (by norm_num : (0 : ℚ) < 3)]
    have hq : (3 : ℚ) * (k : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy
    linarith

lemma q2_le_mul_q1 (y k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ y) :
    q2 y k ≤ q1 y k * q1 y k := by
  unfold q2 q1
  have hy0 : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
  have hden : (0 : ℚ) < ((y * (y - 1) : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [div_mul_div_comm, div_le_div_iff₀ hden (mul_pos hy0 hy0)]
  have hnat : k * (k - 1) * (y * y) ≤ k * k * (y * (y - 1)) := by
    have h1 : (k - 1) * y ≤ k * (y - 1) := by
      zify [show 1 ≤ k by omega, show 1 ≤ y by omega]
      nlinarith
    calc k * (k - 1) * (y * y) = (k * y) * ((k - 1) * y) := by ring
      _ ≤ (k * y) * (k * (y - 1)) := Nat.mul_le_mul_left _ h1
      _ = k * k * (y * (y - 1)) := by ring
  exact_mod_cast hnat

lemma q3_le_mul_q2 (y k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ y) :
    q3 y k ≤ q1 y k * q2 y k := by
  by_cases hk2 : k < 2
  · have hk1 : k = 1 := by omega
    subst hk1; unfold q3 q2; simp
  · unfold q3 q2 q1
    have hden3 : (0 : ℚ) < ((y * (y - 1) * (y - 2) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hden2 : (0 : ℚ) < (y : ℚ) * ((y * (y - 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    rw [div_mul_div_comm, div_le_div_iff₀ hden3 hden2]
    have hnat : k * (k - 1) * (k - 2) * (y * (y * (y - 1))) ≤
        k * (k * (k - 1)) * (y * (y - 1) * (y - 2)) := by
      have h1 : (k - 2) * y ≤ k * (y - 2) := by
        zify [show 2 ≤ k by omega, show 2 ≤ y by omega]
        nlinarith
      calc k * (k - 1) * (k - 2) * (y * (y * (y - 1)))
          = (k * (k - 1) * y * (y - 1)) * ((k - 2) * y) := by ring
        _ ≤ (k * (k - 1) * y * (y - 1)) * (k * (y - 2)) := Nat.mul_le_mul_left _ h1
        _ = k * (k * (k - 1)) * (y * (y - 1) * (y - 2)) := by ring
    exact_mod_cast hnat

lemma q4_le_mul_q3 (y k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ y) :
    q4 y k ≤ q1 y k * q3 y k := by
  by_cases hk3 : k < 3
  · have : k - 2 = 0 := by omega
    unfold q4 q3; simp [this]
  · unfold q4 q3 q1
    have hden4 : (0 : ℚ) < ((y * (y - 1) * (y - 2) * (y - 3) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hden3 : (0 : ℚ) < (y : ℚ) * ((y * (y - 1) * (y - 2) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega)
        (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    rw [div_mul_div_comm, div_le_div_iff₀ hden4 hden3]
    have hnat : k * (k - 1) * (k - 2) * (k - 3) * (y * (y * (y - 1) * (y - 2))) ≤
        k * (k * (k - 1) * (k - 2)) * (y * (y - 1) * (y - 2) * (y - 3)) := by
      have h1 : (k - 3) * y ≤ k * (y - 3) := by
        zify [show 3 ≤ k by omega, show 3 ≤ y by omega]
        nlinarith
      calc k * (k - 1) * (k - 2) * (k - 3) * (y * (y * (y - 1) * (y - 2)))
          = (k * (k - 1) * (k - 2) * y * (y - 1) * (y - 2)) * ((k - 3) * y) := by ring
        _ ≤ (k * (k - 1) * (k - 2) * y * (y - 1) * (y - 2)) * (k * (y - 3)) :=
            Nat.mul_le_mul_left _ h1
        _ = k * (k * (k - 1) * (k - 2)) * (y * (y - 1) * (y - 2) * (y - 3)) := by ring
    exact_mod_cast hnat

lemma choose_pred3_eq_mul_div (a b : ℕ) (hb : 3 ≤ b) (hab : b ≤ a) :
    ((a - 3).choose (b - 3) : ℚ) / (a.choose b : ℚ) =
      ((b * (b - 1) * (b - 2) : ℕ) : ℚ) / ((a * (a - 1) * (a - 2) : ℕ) : ℚ) := by
  have h1 := choose_pred2_eq_mul_div (R := ℚ) a b (by omega) hab
  have h2 := choose_pred_eq_mul_div (R := ℚ) (a - 2) (b - 2) (by omega) (by omega)
  rw [show a - 2 - 1 = a - 3 by omega, show b - 2 - 1 = b - 3 by omega] at h2
  have hc2 : ((a - 2).choose (b - 2) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b - 2 ≤ a - 2)).ne'
  calc ((a - 3).choose (b - 3) : ℚ) / (a.choose b : ℚ)
      = (((a - 3).choose (b - 3) : ℚ) / ((a - 2).choose (b - 2) : ℚ)) *
          (((a - 2).choose (b - 2) : ℚ) / (a.choose b : ℚ)) := by
        field_simp [hc2]
    _ = ((b - 2 : ℕ) : ℚ) / ((a - 2 : ℕ) : ℚ) *
          (((b * (b - 1) : ℕ) : ℚ) / ((a * (a - 1) : ℕ) : ℚ)) := by rw [h2, h1]
    _ = ((b * (b - 1) * (b - 2) : ℕ) : ℚ) / ((a * (a - 1) * (a - 2) : ℕ) : ℚ) := by
        push_cast; ring

lemma choose_pred4_eq_mul_div (a b : ℕ) (hb : 4 ≤ b) (hab : b ≤ a) :
    ((a - 4).choose (b - 4) : ℚ) / (a.choose b : ℚ) =
      ((b * (b - 1) * (b - 2) * (b - 3) : ℕ) : ℚ) /
        ((a * (a - 1) * (a - 2) * (a - 3) : ℕ) : ℚ) := by
  have h1 := choose_pred3_eq_mul_div a b (by omega) hab
  have h2 := choose_pred_eq_mul_div (R := ℚ) (a - 3) (b - 3) (by omega) (by omega)
  rw [show a - 3 - 1 = a - 4 by omega, show b - 3 - 1 = b - 4 by omega] at h2
  have hc3 : ((a - 3).choose (b - 3) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b - 3 ≤ a - 3)).ne'
  calc ((a - 4).choose (b - 4) : ℚ) / (a.choose b : ℚ)
      = (((a - 4).choose (b - 4) : ℚ) / ((a - 3).choose (b - 3) : ℚ)) *
          (((a - 3).choose (b - 3) : ℚ) / (a.choose b : ℚ)) := by
        field_simp [hc3]
    _ = ((b - 3 : ℕ) : ℚ) / ((a - 3 : ℕ) : ℚ) *
          (((b * (b - 1) * (b - 2) : ℕ) : ℚ) / ((a * (a - 1) * (a - 2) : ℕ) : ℚ)) := by
        rw [h2, h1]
    _ = ((b * (b - 1) * (b - 2) * (b - 3) : ℕ) : ℚ) /
          ((a * (a - 1) * (a - 2) * (a - 3) : ℕ) : ℚ) := by
        push_cast; ring

end FallingRatios

section DistinctTupleIdentities

variable {α : Type*} [DecidableEq α]

private def psum (a : α → ℚ) (m : ℕ) (S : Finset α) : ℚ := ∑ i ∈ S, (a i) ^ m

private def D11 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, a i * a j

private def D21 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * a j

private def D31 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 3 * a j

private def D22 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * (a j) ^ 2

private def D111 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * a l

private def D211 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l

private def D1111 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j,
    ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m

private lemma sum_erase_eq (S : Finset α) (f : α → ℚ) {i : α} (hi : i ∈ S) :
    ∑ j ∈ S.erase i, f j = (∑ j ∈ S, f j) - f i := by
  have h := add_sum_erase S f hi
  linarith

private lemma D11_eq (a : α → ℚ) (S : Finset α) :
    D11 a S = (psum a 1 S) ^ 2 - psum a 2 S := by
  unfold D11 psum
  have h1 : ∀ i ∈ S, ∑ j ∈ S.erase i, a i * a j = a i * ((∑ j ∈ S, a j) - a i) := by
    intro i hi; rw [← mul_sum, sum_erase_eq S a hi]
  rw [sum_congr rfl h1]
  have h2 : ∀ i, a i * ((∑ j ∈ S, a j) - a i) = a i * (∑ j ∈ S, a j) - (a i) ^ 2 := fun i => by ring
  simp_rw [h2, sum_sub_distrib, ← sum_mul, pow_one, sq]

private lemma D21_eq (a : α → ℚ) (S : Finset α) :
    D21 a S = psum a 2 S * psum a 1 S - psum a 3 S := by
  unfold D21 psum
  have h1 : ∀ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * a j = (a i) ^ 2 * ((∑ j ∈ S, a j) - a i) := by
    intro i hi; rw [← mul_sum, sum_erase_eq S a hi]
  rw [sum_congr rfl h1]
  have h2 : ∀ i, (a i) ^ 2 * ((∑ j ∈ S, a j) - a i) = (a i) ^ 2 * (∑ j ∈ S, a j) - (a i) ^ 3 :=
    fun i => by ring
  simp_rw [h2, sum_sub_distrib, ← sum_mul, pow_one]

private lemma D31_eq (a : α → ℚ) (S : Finset α) :
    D31 a S = psum a 3 S * psum a 1 S - psum a 4 S := by
  unfold D31 psum
  have h1 : ∀ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 3 * a j = (a i) ^ 3 * ((∑ j ∈ S, a j) - a i) := by
    intro i hi; rw [← mul_sum, sum_erase_eq S a hi]
  rw [sum_congr rfl h1]
  have h2 : ∀ i, (a i) ^ 3 * ((∑ j ∈ S, a j) - a i) = (a i) ^ 3 * (∑ j ∈ S, a j) - (a i) ^ 4 :=
    fun i => by ring
  simp_rw [h2, sum_sub_distrib, ← sum_mul, pow_one]

private lemma D22_eq (a : α → ℚ) (S : Finset α) :
    D22 a S = (psum a 2 S) ^ 2 - psum a 4 S := by
  unfold D22 psum
  have h1 : ∀ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * (a j) ^ 2 =
      (a i) ^ 2 * ((∑ j ∈ S, (a j) ^ 2) - (a i) ^ 2) := by
    intro i hi; rw [← mul_sum, sum_erase_eq S (fun j => (a j) ^ 2) hi]
  rw [sum_congr rfl h1]
  have h2 : ∀ i, (a i) ^ 2 * ((∑ j ∈ S, (a j) ^ 2) - (a i) ^ 2) =
      (a i) ^ 2 * (∑ j ∈ S, (a j) ^ 2) - (a i) ^ 4 := fun i => by ring
  simp_rw [h2, sum_sub_distrib, ← sum_mul, sq]

private lemma D111_eq (a : α → ℚ) (S : Finset α) :
    D111 a S = (psum a 1 S) ^ 3 - 3 * psum a 2 S * psum a 1 S + 2 * psum a 3 S := by
  unfold D111
  have hinner : ∀ i ∈ S, ∀ j ∈ S.erase i,
      ∑ l ∈ (S.erase i).erase j, a i * a j * a l =
      a i * a j * (psum a 1 S - a i - a j) := by
    intro i hi j hj
    rw [← mul_sum, sum_erase_eq (S.erase i) a hj, sum_erase_eq S a hi]
    unfold psum; simp only [pow_one]
  have h1 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * a l) =
      psum a 1 S * D11 a S - D21 a S - (∑ i ∈ S, ∑ j ∈ S.erase i, a i * (a j) ^ 2) := by
    have hrw : ∀ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * a l =
        psum a 1 S * (∑ j ∈ S.erase i, a i * a j) - (∑ j ∈ S.erase i, (a i) ^ 2 * a j) -
        (∑ j ∈ S.erase i, a i * (a j) ^ 2) := by
      intro i hi
      rw [sum_congr rfl (hinner i hi)]
      have hterm : ∀ j, a i * a j * (psum a 1 S - a i - a j) =
          psum a 1 S * (a i * a j) - (a i) ^ 2 * a j - a i * (a j) ^ 2 := fun j => by ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum]
    rw [sum_congr rfl hrw, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  have hsym : (∑ i ∈ S, ∑ j ∈ S.erase i, a i * (a j) ^ 2) = D21 a S := by
    unfold D21
    have hswap : (∑ i ∈ S, ∑ j ∈ S.erase i, a i * (a j) ^ 2) =
        ∑ i ∈ S, ∑ j ∈ S, if j ≠ i then a i * (a j) ^ 2 else 0 := by
      apply sum_congr rfl; intro i _; rw [← sum_filter, filter_ne']
    have hswap2 : (∑ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * a j) =
        ∑ i ∈ S, ∑ j ∈ S, if j ≠ i then (a i) ^ 2 * a j else 0 := by
      apply sum_congr rfl; intro i _; rw [← sum_filter, filter_ne']
    rw [hswap, hswap2, sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _
    have hc : j ≠ i ↔ i ≠ j := ne_comm
    by_cases h : i ≠ j <;> simp [h, hc, mul_comm]
  rw [h1, hsym, D11_eq, D21_eq]
  ring

private lemma D211_eq (a : α → ℚ) (S : Finset α) :
    D211 a S = psum a 2 S * (psum a 1 S) ^ 2 - (psum a 2 S) ^ 2 -
      2 * psum a 3 S * psum a 1 S + 2 * psum a 4 S := by
  unfold D211
  have hinner : ∀ i ∈ S, ∀ j ∈ S.erase i,
      ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l =
      (a i) ^ 2 * a j * (psum a 1 S - a i - a j) := by
    intro i hi j hj
    rw [← mul_sum, sum_erase_eq (S.erase i) a hj, sum_erase_eq S a hi]
    unfold psum; simp only [pow_one]
  have h1 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l) =
      psum a 1 S * D21 a S - D31 a S - D22 a S := by
    have hrw : ∀ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l =
        psum a 1 S * (∑ j ∈ S.erase i, (a i) ^ 2 * a j) - (∑ j ∈ S.erase i, (a i) ^ 3 * a j) -
        (∑ j ∈ S.erase i, (a i) ^ 2 * (a j) ^ 2) := by
      intro i hi
      rw [sum_congr rfl (hinner i hi)]
      have hterm : ∀ j, (a i) ^ 2 * a j * (psum a 1 S - a i - a j) =
          psum a 1 S * ((a i) ^ 2 * a j) - (a i) ^ 3 * a j - (a i) ^ 2 * (a j) ^ 2 :=
        fun j => by ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum]
    rw [sum_congr rfl hrw, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  rw [h1, D21_eq, D31_eq, D22_eq]
  ring

private lemma triple_swap_symm (S : Finset α) (f : α → α → α → ℚ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, f i j l) =
    ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j l else 0 := by
  apply sum_congr rfl; intro i _
  have h1 : ∀ j ∈ S.erase i,
      (∑ l ∈ (S.erase i).erase j, f i j l) =
      ∑ l ∈ S, if i ≠ l ∧ j ≠ l then f i j l else 0 := by
    intro j _
    rw [← sum_filter]
    congr 1; ext l
    simp only [mem_erase, mem_filter]
    tauto
  rw [sum_congr rfl h1]
  rw [← filter_ne' S i, sum_filter]
  apply sum_congr rfl; intro j _
  by_cases hji : j ≠ i
  · rw [if_pos hji]
    apply sum_congr rfl; intro l _
    have hij : i ≠ j := hji.symm
    by_cases h : i ≠ l ∧ j ≠ l
    · rw [if_pos h, if_pos ⟨hij, h⟩]
    · rw [if_neg h, if_neg (fun ⟨_, h'⟩ => h h')]
  · rw [if_neg hji]
    symm
    apply sum_eq_zero; intro l _
    rw [if_neg (fun ⟨hij, _⟩ => hji hij.symm)]

private lemma D1111_eq (a : α → ℚ) (S : Finset α) :
    D1111 a S = (psum a 1 S) ^ 4 - 6 * psum a 2 S * (psum a 1 S) ^ 2 +
      8 * psum a 3 S * psum a 1 S + 3 * (psum a 2 S) ^ 2 - 6 * psum a 4 S := by
  unfold D1111
  have hinner : ∀ i ∈ S, ∀ j ∈ S.erase i, ∀ l ∈ (S.erase i).erase j,
      ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m =
      a i * a j * a l * (psum a 1 S - a i - a j - a l) := by
    intro i hi j hj l hl
    rw [← mul_sum, sum_erase_eq ((S.erase i).erase j) a hl,
      sum_erase_eq (S.erase i) a hj, sum_erase_eq S a hi]
    unfold psum; simp only [pow_one]
  have h1 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j,
        ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m) =
      psum a 1 S * D111 a S - D211 a S -
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * (a j) ^ 2 * a l) -
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * (a l) ^ 2) := by
    have hrw : ∀ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j,
          ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m =
        psum a 1 S * (∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * a l) -
        (∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l) -
        (∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * (a j) ^ 2 * a l) -
        (∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * (a l) ^ 2) := by
      intro i hi
      have hrw2 : ∀ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j,
            ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m =
          psum a 1 S * (∑ l ∈ (S.erase i).erase j, a i * a j * a l) -
          (∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l) -
          (∑ l ∈ (S.erase i).erase j, a i * (a j) ^ 2 * a l) -
          (∑ l ∈ (S.erase i).erase j, a i * a j * (a l) ^ 2) := by
        intro j hj
        rw [sum_congr rfl (hinner i hi j hj)]
        have hterm : ∀ l, a i * a j * a l * (psum a 1 S - a i - a j - a l) =
            psum a 1 S * (a i * a j * a l) - (a i) ^ 2 * a j * a l -
            a i * (a j) ^ 2 * a l - a i * a j * (a l) ^ 2 := fun l => by ring
        simp_rw [hterm, sum_sub_distrib, ← mul_sum]
      rw [sum_congr rfl hrw2, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    rw [sum_congr rfl hrw, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  have hsym1 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * (a j) ^ 2 * a l) =
      D211 a S := by
    unfold D211
    rw [triple_swap_symm, triple_swap_symm, sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro l _
    by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩]; ring
    · rw [if_neg h, if_neg (fun ⟨a, b, c⟩ => h ⟨a.symm, c, b⟩)]
  have hsym2 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * (a l) ^ 2) =
      D211 a S := by
    unfold D211
    rw [triple_swap_symm, triple_swap_symm]
    calc (∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, if i ≠ j ∧ i ≠ l ∧ j ≠ l then a i * a j * (a l) ^ 2 else 0)
        = ∑ i ∈ S, ∑ l ∈ S, ∑ j ∈ S, if i ≠ j ∧ i ≠ l ∧ j ≠ l then a i * a j * (a l) ^ 2 else 0 := by
          apply sum_congr rfl; intro i _; exact sum_comm
      _ = ∑ l ∈ S, ∑ i ∈ S, ∑ j ∈ S, if i ≠ j ∧ i ≠ l ∧ j ≠ l then a i * a j * (a l) ^ 2 else 0 :=
          sum_comm
      _ = ∑ l ∈ S, ∑ i ∈ S, ∑ j ∈ S, if l ≠ i ∧ l ≠ j ∧ i ≠ j then (a l) ^ 2 * a i * a j else 0 := by
          apply sum_congr rfl; intro l _
          apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro j _
          by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
          · rw [if_pos h, if_pos ⟨h.2.1.symm, h.2.2.symm, h.1⟩]; ring
          · rw [if_neg h, if_neg (fun ⟨a, b, c⟩ => h ⟨c, a.symm, b.symm⟩)]
  rw [h1, hsym1, hsym2, D111_eq, D211_eq]
  ring

private lemma pow4_decomp (a : α → ℚ) (S : Finset α) :
    (psum a 1 S) ^ 4 =
      psum a 4 S + 4 * D31 a S + 3 * D22 a S + 6 * D211 a S + D1111 a S := by
  rw [D31_eq, D22_eq, D211_eq, D1111_eq]
  ring

private lemma pow2_decomp (a : α → ℚ) (S : Finset α) :
    (psum a 1 S) ^ 2 = psum a 2 S + D11 a S := by
  rw [D11_eq]; ring

end DistinctTupleIdentities

section Moments

variable {α : Type*} [DecidableEq α]

private lemma card_filter_subset_powersetCard (Y U : Finset α) (k : ℕ) (hUY : U ⊆ Y) :
    ((Y.powersetCard k).filter (U ⊆ ·)).card =
      if k < U.card then 0 else (Y.card - U.card).choose (k - U.card) := by
  split_ifs with hlt
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTc, hUT⟩ := mem_filter.mp hT
    have hcard := card_le_card hUT
    rw [(mem_powersetCard.mp hTc).2] at hcard
    omega
  · exact Finset.card_filter_powersetCard_subset U Y k hUY (by omega)

private lemma expect_indicator_subset (Y U : Finset α) (k : ℕ) (hUY : U ⊆ Y)
    (hk : 1 ≤ k) (hy : k ≤ Y.card) :
    ((Y.powersetCard k).filter (U ⊆ ·)).card / (Y.card.choose k : ℚ) =
      if U.card = 1 then q1 Y.card k
      else if U.card = 2 then q2 Y.card k
      else if U.card = 3 then q3 Y.card k
      else if U.card = 4 then q4 Y.card k
      else ((Y.powersetCard k).filter (U ⊆ ·)).card / (Y.card.choose k : ℚ) := by
  split_ifs with h1 h2 h3 h4
  · rw [card_filter_subset_powersetCard Y U k hUY, h1, if_neg (by omega : ¬ k < 1)]
    exact choose_pred_eq_mul_div (R := ℚ) Y.card k hk hy
  · rw [card_filter_subset_powersetCard Y U k hUY, h2]
    by_cases hk2 : k < 2
    · rw [if_pos hk2, Nat.cast_zero, zero_div]
      have hk1 : k = 1 := by omega
      subst hk1; unfold q2; simp
    · rw [if_neg hk2]
      exact choose_pred2_eq_mul_div (R := ℚ) Y.card k (by omega) hy
  · rw [card_filter_subset_powersetCard Y U k hUY, h3]
    by_cases hk3 : k < 3
    · rw [if_pos hk3, Nat.cast_zero, zero_div]
      have : k - 2 = 0 := by omega
      unfold q3; simp [this]
    · rw [if_neg hk3]
      exact choose_pred3_eq_mul_div Y.card k (by omega) hy
  · rw [card_filter_subset_powersetCard Y U k hUY, h4]
    by_cases hk4 : k < 4
    · rw [if_pos hk4, Nat.cast_zero, zero_div]
      have : k - 3 = 0 := by omega
      unfold q4; simp [this]
    · rw [if_neg hk4]
      exact choose_pred4_eq_mul_div Y.card k (by omega) hy
  · rfl

private lemma expect_single_sum (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (f : α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, f i) = q1 Y.card k * ∑ i ∈ Y, f i := by
  unfold expect
  have h1 : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, f i) =
      ∑ i ∈ Y, f i * (((Y.powersetCard k).filter (({i} : Finset α) ⊆ ·)).card : ℚ) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, f i) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, if ({i} : Finset α) ⊆ T then f i else 0 := by
      apply sum_congr rfl; intro T hT
      simp only [singleton_subset_iff]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hT).1]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl; intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_div, mul_sum]
  apply sum_congr rfl; intro i hi
  have he := expect_indicator_subset Y {i} k (singleton_subset_iff.mpr hi) hk hy
  simp only [card_singleton, if_true] at he
  rw [mul_div_assoc, he, mul_comm]

private lemma expect_pair_sum (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (f : α → α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, ∑ j ∈ T.erase i, f i j) =
      q2 Y.card k * ∑ i ∈ Y, ∑ j ∈ Y.erase i, f i j := by
  unfold expect
  have h1 : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i, f i j) =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i,
        f i j * (((Y.powersetCard k).filter (({i, j} : Finset α) ⊆ ·)).card : ℚ) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i, f i j) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, ∑ j ∈ Y.erase i,
          if ({i, j} : Finset α) ⊆ T then f i j else 0 := by
      apply sum_congr rfl; intro T hT
      have hTY := (mem_powersetCard.mp hT).1
      have hinner : ∀ i ∈ Y,
          (∑ j ∈ Y.erase i, if ({i, j} : Finset α) ⊆ T then f i j else 0) =
          if i ∈ T then ∑ j ∈ T.erase i, f i j else 0 := by
        intro i _
        by_cases hiT : i ∈ T
        · simp only [hiT, if_true, insert_subset_iff, singleton_subset_iff, true_and]
          rw [← sum_filter]
          congr 1; ext j
          simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hjT⟩ => ⟨hne, hjT⟩, fun ⟨hne, hjT⟩ => ⟨⟨hne, hTY hjT⟩, hjT⟩⟩
        · simp only [hiT, if_false, insert_subset_iff, false_and, sum_const_zero]
      rw [sum_congr rfl hinner, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_div, mul_sum]
  apply sum_congr rfl; intro i hi
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro j hj
  have hne : i ≠ j := (mem_erase.mp hj).1.symm
  have hjY : j ∈ Y := (mem_erase.mp hj).2
  have hsub : ({i, j} : Finset α) ⊆ Y := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact hi
    · rwa [mem_singleton.mp hx]
  have he := expect_indicator_subset Y {i, j} k hsub hk hy
  rw [card_pair hne] at he
  simp only [show (2 : ℕ) ≠ 1 by decide, if_false, if_true] at he
  rw [mul_div_assoc, he, mul_comm]

private lemma expect_triple_sum (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (f : α → α → α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j, f i j l) =
      q3 Y.card k * ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j, f i j l := by
  unfold expect
  have h1 : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i,
        ∑ l ∈ (T.erase i).erase j, f i j l) =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
        f i j l * (((Y.powersetCard k).filter (({i, j, l} : Finset α) ⊆ ·)).card : ℚ) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i,
          ∑ l ∈ (T.erase i).erase j, f i j l) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
          if ({i, j, l} : Finset α) ⊆ T then f i j l else 0 := by
      apply sum_congr rfl; intro T hT
      have hTY := (mem_powersetCard.mp hT).1
      have hmid : ∀ i ∈ Y,
          (∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
            if ({i, j, l} : Finset α) ⊆ T then f i j l else 0) =
          if i ∈ T then ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j, f i j l else 0 := by
        intro i _
        by_cases hiT : i ∈ T
        · simp only [hiT, if_true]
          have hin : ∀ j ∈ Y.erase i,
              (∑ l ∈ (Y.erase i).erase j, if ({i, j, l} : Finset α) ⊆ T then f i j l else 0) =
              if j ∈ T then ∑ l ∈ (T.erase i).erase j, f i j l else 0 := by
            intro j _
            by_cases hjT : j ∈ T
            · simp only [hjT, if_true, insert_subset_iff, singleton_subset_iff, hiT, true_and]
              rw [← sum_filter]
              congr 1; ext l
              simp only [mem_filter, mem_erase]
              exact ⟨fun ⟨⟨h1, h2, _⟩, hlT⟩ => ⟨h1, h2, hlT⟩,
                fun ⟨h1, h2, hlT⟩ => ⟨⟨h1, h2, hTY hlT⟩, hlT⟩⟩
            · simp only [hjT, if_false, insert_subset_iff, hiT, true_and, false_and, sum_const_zero]
          rw [sum_congr rfl hin, ← sum_filter]
          congr 1; ext j
          simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hjT⟩ => ⟨hne, hjT⟩, fun ⟨hne, hjT⟩ => ⟨⟨hne, hTY hjT⟩, hjT⟩⟩
        · simp only [hiT, if_false, insert_subset_iff, false_and, sum_const_zero]
      rw [sum_congr rfl hmid, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [sum_comm]
    apply sum_congr rfl; intro l _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_div, mul_sum]
  apply sum_congr rfl; intro i hi
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro j hj
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro l hl
  have hji : j ≠ i := (mem_erase.mp hj).1
  have hjY : j ∈ Y := (mem_erase.mp hj).2
  have hlj : l ≠ j := (mem_erase.mp hl).1
  have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
  have hlY : l ∈ Y := (mem_erase.mp (mem_erase.mp hl).2).2
  have hsub : ({i, j, l} : Finset α) ⊆ Y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({i, j, l} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_pair hlj.symm]
    simp [hji.symm, hli.symm]
  have he := expect_indicator_subset Y {i, j, l} k hsub hk hy
  rw [hcard] at he
  simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, if_false, if_true] at he
  rw [mul_div_assoc, he, mul_comm]

private lemma expect_quad_sum (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (f : α → α → α → α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j,
        ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m) =
      q4 Y.card k * ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
        ∑ m ∈ ((Y.erase i).erase j).erase l, f i j l m := by
  unfold expect
  have h1 : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i,
        ∑ l ∈ (T.erase i).erase j, ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m) =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
        ∑ m ∈ ((Y.erase i).erase j).erase l,
        f i j l m * (((Y.powersetCard k).filter (({i, j, l, m} : Finset α) ⊆ ·)).card : ℚ) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i,
          ∑ l ∈ (T.erase i).erase j, ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
          ∑ m ∈ ((Y.erase i).erase j).erase l,
          if ({i, j, l, m} : Finset α) ⊆ T then f i j l m else 0 := by
      apply sum_congr rfl; intro T hT
      have hTY := (mem_powersetCard.mp hT).1
      have h1' : ∀ i ∈ Y,
          (∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
            ∑ m ∈ ((Y.erase i).erase j).erase l,
            if ({i, j, l, m} : Finset α) ⊆ T then f i j l m else 0) =
          if i ∈ T then ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j,
            ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m else 0 := by
        intro i _
        by_cases hiT : i ∈ T
        · simp only [hiT, if_true]
          have h2' : ∀ j ∈ Y.erase i,
              (∑ l ∈ (Y.erase i).erase j, ∑ m ∈ ((Y.erase i).erase j).erase l,
                if ({i, j, l, m} : Finset α) ⊆ T then f i j l m else 0) =
              if j ∈ T then ∑ l ∈ (T.erase i).erase j,
                ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m else 0 := by
            intro j _
            by_cases hjT : j ∈ T
            · simp only [hjT, if_true]
              have h3' : ∀ l ∈ (Y.erase i).erase j,
                  (∑ m ∈ ((Y.erase i).erase j).erase l,
                    if ({i, j, l, m} : Finset α) ⊆ T then f i j l m else 0) =
                  if l ∈ T then ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m else 0 := by
                intro l _
                by_cases hlT : l ∈ T
                · simp only [hlT, if_true, insert_subset_iff, singleton_subset_iff,
                    hiT, hjT, true_and]
                  rw [← sum_filter]
                  congr 1; ext m
                  simp only [mem_filter, mem_erase]
                  exact ⟨fun ⟨⟨a1, a2, a3, _⟩, hmT⟩ => ⟨a1, a2, a3, hmT⟩,
                    fun ⟨a1, a2, a3, hmT⟩ => ⟨⟨a1, a2, a3, hTY hmT⟩, hmT⟩⟩
                · simp only [hlT, if_false, insert_subset_iff, hiT, hjT, true_and,
                    false_and, sum_const_zero]
              rw [sum_congr rfl h3', ← sum_filter]
              congr 1; ext l
              simp only [mem_filter, mem_erase]
              exact ⟨fun ⟨⟨a1, a2, _⟩, hlT⟩ => ⟨a1, a2, hlT⟩,
                fun ⟨a1, a2, hlT⟩ => ⟨⟨a1, a2, hTY hlT⟩, hlT⟩⟩
            · simp only [hjT, if_false, insert_subset_iff, hiT, true_and, false_and,
                sum_const_zero]
          rw [sum_congr rfl h2', ← sum_filter]
          congr 1; ext j
          simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hjT⟩ => ⟨hne, hjT⟩, fun ⟨hne, hjT⟩ => ⟨⟨hne, hTY hjT⟩, hjT⟩⟩
        · simp only [hiT, if_false, insert_subset_iff, false_and, sum_const_zero]
      rw [sum_congr rfl h1', ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [sum_comm]
    apply sum_congr rfl; intro l _
    rw [sum_comm]
    apply sum_congr rfl; intro m _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_div, mul_sum]
  apply sum_congr rfl; intro i hi
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro j hj
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro l hl
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro m hm
  have hji : j ≠ i := (mem_erase.mp hj).1
  have hjY : j ∈ Y := (mem_erase.mp hj).2
  have hlj : l ≠ j := (mem_erase.mp hl).1
  have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
  have hlY : l ∈ Y := (mem_erase.mp (mem_erase.mp hl).2).2
  have hml : m ≠ l := (mem_erase.mp hm).1
  have hmj : m ≠ j := (mem_erase.mp (mem_erase.mp hm).2).1
  have hmi : m ≠ i := (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1
  have hmY : m ∈ Y := (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).2
  have hsub : ({i, j, l, m} : Finset α) ⊆ Y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({i, j, l, m} : Finset α).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hml.symm]
    · simp [hlj.symm, hmj.symm]
    · simp [hji.symm, hli.symm, hmi.symm]
  have he := expect_indicator_subset Y {i, j, l, m} k hsub hk hy
  rw [hcard] at he
  simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
    show (4 : ℕ) ≠ 3 by decide, if_false, if_true] at he
  rw [mul_div_assoc, he, mul_comm]

/-- Exact second moment of a mean-zero level-1 function `L(T) = ∑_{i ∈ T} a_i`. -/
theorem level1_second_moment (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    expect Y k (fun T => (∑ i ∈ T, a i) ^ 2) =
      (q1 Y.card k - q2 Y.card k) * (∑ i ∈ Y, (a i) ^ 2) := by
  have hdecomp : ∀ T, (∑ i ∈ T, a i) ^ 2 = psum a 2 T + D11 a T := by
    intro T
    have h := pow2_decomp a T
    simpa only [psum, pow_one] using h
  simp_rw [hdecomp]
  have hadd : expect Y k (fun T => psum a 2 T + D11 a T) =
      expect Y k (psum a 2) + expect Y k (D11 a) := by
    unfold expect; rw [sum_add_distrib, add_div]
  rw [hadd]
  have h1 : expect Y k (psum a 2) = q1 Y.card k * psum a 2 Y :=
    expect_single_sum Y k hk hy (fun i => (a i) ^ 2)
  have h2 : expect Y k (D11 a) = q2 Y.card k * D11 a Y :=
    expect_pair_sum Y k hk hy (fun i j => a i * a j)
  rw [h1, h2, D11_eq]
  have hp1 : psum a 1 Y = 0 := by unfold psum; simpa only [pow_one] using hsum
  rw [hp1]
  unfold psum; ring

/-- Second-moment lower bound: `p * (1 - p) * A₂ ≤ E[L^2]`. -/
theorem level1_second_moment_ge (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    q1 Y.card k * (1 - q1 Y.card k) * (∑ i ∈ Y, (a i) ^ 2) ≤
      expect Y k (fun T => (∑ i ∈ T, a i) ^ 2) := by
  rw [level1_second_moment Y k hk (by omega) a hsum]
  have hq2 := q2_le_mul_q1 Y.card k hk hy
  have hA2 : 0 ≤ ∑ i ∈ Y, (a i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- Exact fourth moment of a mean-zero level-1 function `L(T) = ∑_{i ∈ T} a_i`. -/
theorem level1_fourth_moment (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    expect Y k (fun T => (∑ i ∈ T, a i) ^ 4) =
      (q1 Y.card k - 7 * q2 Y.card k + 12 * q3 Y.card k - 6 * q4 Y.card k) *
        (∑ i ∈ Y, (a i) ^ 4) +
      3 * (q2 Y.card k - 2 * q3 Y.card k + q4 Y.card k) *
        (∑ i ∈ Y, (a i) ^ 2) ^ 2 := by
  have hdecomp : ∀ T, (∑ i ∈ T, a i) ^ 4 =
      psum a 4 T + 4 * D31 a T + 3 * D22 a T + 6 * D211 a T + D1111 a T := by
    intro T
    have h := pow4_decomp a T
    simpa only [psum, pow_one] using h
  simp_rw [hdecomp]
  have hlin : expect Y k (fun T => psum a 4 T + 4 * D31 a T + 3 * D22 a T + 6 * D211 a T + D1111 a T) =
      expect Y k (psum a 4) + 4 * expect Y k (D31 a) + 3 * expect Y k (D22 a) +
      6 * expect Y k (D211 a) + expect Y k (D1111 a) := by
    unfold expect
    simp only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
  rw [hlin]
  have h1 : expect Y k (psum a 4) = q1 Y.card k * psum a 4 Y :=
    expect_single_sum Y k hk hy (fun i => (a i) ^ 4)
  have h2 : expect Y k (D31 a) = q2 Y.card k * D31 a Y :=
    expect_pair_sum Y k hk hy (fun i j => (a i) ^ 3 * a j)
  have h3 : expect Y k (D22 a) = q2 Y.card k * D22 a Y :=
    expect_pair_sum Y k hk hy (fun i j => (a i) ^ 2 * (a j) ^ 2)
  have h4 : expect Y k (D211 a) = q3 Y.card k * D211 a Y :=
    expect_triple_sum Y k hk hy (fun i j l => (a i) ^ 2 * a j * a l)
  have h5 : expect Y k (D1111 a) = q4 Y.card k * D1111 a Y :=
    expect_quad_sum Y k hk hy (fun i j l m => a i * a j * a l * a m)
  rw [h1, h2, h3, h4, h5, D31_eq, D22_eq, D211_eq, D1111_eq]
  have hp1 : psum a 1 Y = 0 := by unfold psum; simpa only [pow_one] using hsum
  rw [hp1]
  unfold psum; ring

/-- Universal fourth-moment bound: `E[L^4] ≤ p * A₂^2` whenever `p = k / y ≤ 1/3`. -/
theorem level1_fourth_moment_le (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    expect Y k (fun T => (∑ i ∈ T, a i) ^ 4) ≤
      q1 Y.card k * (∑ i ∈ Y, (a i) ^ 2) ^ 2 := by
  rw [level1_fourth_moment Y k hk (by omega) a hsum]
  set p := q1 Y.card k
  set r2 := q2 Y.card k
  set r3 := q3 Y.card k
  set r4 := q4 Y.card k
  set A2 := ∑ i ∈ Y, (a i) ^ 2
  set A4 := ∑ i ∈ Y, (a i) ^ 4
  have hp0 : 0 ≤ p := q1_nonneg Y.card k
  have hp3 : p ≤ 1 / 3 := q1_le_one_third Y.card k hy
  have hr20 : 0 ≤ r2 := q2_nonneg Y.card k
  have hr30 : 0 ≤ r3 := q3_nonneg Y.card k
  have hr40 : 0 ≤ r4 := q4_nonneg Y.card k
  have hr2 : r2 ≤ p * p := q2_le_mul_q1 Y.card k hk hy
  have hr3 : r3 ≤ p * r2 := q3_le_mul_q2 Y.card k hk hy
  have hr4 : r4 ≤ p * r3 := q4_le_mul_q3 Y.card k hk hy
  have hA4_nonneg : 0 ≤ A4 := sum_nonneg fun i _ => by positivity
  have hA2_nonneg : 0 ≤ A2 := sum_nonneg fun i _ => sq_nonneg _
  have hA4_le : A4 ≤ A2 ^ 2 := by
    have hD22 := D22_eq a Y
    have hD22_nonneg : 0 ≤ D22 a Y :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity
    change A4 ≤ A2 ^ 2
    have : D22 a Y = A2 ^ 2 - A4 := hD22
    linarith
  by_cases hc : 0 ≤ p - 7 * r2 + 12 * r3 - 6 * r4
  · have hstep : (p - 7 * r2 + 12 * r3 - 6 * r4) * A4 + 3 * (r2 - 2 * r3 + r4) * A2 ^ 2 ≤
        (p - 4 * r2 + 6 * r3 - 3 * r4) * A2 ^ 2 := by
      nlinarith
    have hcoef : p - 4 * r2 + 6 * r3 - 3 * r4 ≤ p := by
      have : 3 * r3 ≤ r2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg A2]
  · push Not at hc
    have hstep : (p - 7 * r2 + 12 * r3 - 6 * r4) * A4 + 3 * (r2 - 2 * r3 + r4) * A2 ^ 2 ≤
        3 * (r2 - 2 * r3 + r4) * A2 ^ 2 := by
      nlinarith
    have hcoef : 3 * (r2 - 2 * r3 + r4) ≤ p := by
      have h43 : r4 ≤ r3 := by nlinarith
      have h3p : 3 * r2 ≤ p := by nlinarith
      nlinarith
    nlinarith [sq_nonneg A2]

omit [DecidableEq α] in
/-- Purely rational weighted Cauchy–Schwarz inequality:
`E[g * L]^2 ≤ E[g] * E[g * L^2]` for any nonnegative `g` on `Y.powersetCard k`. -/
lemma expect_weighted_cs (Y : Finset α) (k : ℕ)
    (g L : Finset α → ℚ) (hg : ∀ T ∈ Y.powersetCard k, 0 ≤ g T) :
    (expect Y k (fun T => g T * L T)) ^ 2 ≤
      expect Y k g * expect Y k (fun T => g T * (L T) ^ 2) := by
  unfold expect
  have hsum : (∑ T ∈ Y.powersetCard k, g T * L T) ^ 2 ≤
      (∑ T ∈ Y.powersetCard k, g T) * (∑ T ∈ Y.powersetCard k, g T * (L T) ^ 2) := by
    have h0 : 0 ≤ ∑ T ∈ Y.powersetCard k, ∑ U ∈ Y.powersetCard k,
        g T * g U * (L T - L U) ^ 2 :=
      sum_nonneg fun T hT => sum_nonneg fun U hU =>
        mul_nonneg (mul_nonneg (hg T hT) (hg U hU)) (sq_nonneg _)
    have hexp : (∑ T ∈ Y.powersetCard k, ∑ U ∈ Y.powersetCard k,
          g T * g U * (L T - L U) ^ 2) =
        2 * (∑ T ∈ Y.powersetCard k, g T) * (∑ T ∈ Y.powersetCard k, g T * (L T) ^ 2) -
        2 * (∑ T ∈ Y.powersetCard k, g T * L T) ^ 2 := by
      have hterm : ∀ T U, g T * g U * (L T - L U) ^ 2 =
          (g T * (L T) ^ 2) * g U + g T * (g U * (L U) ^ 2) -
          2 * ((g T * L T) * (g U * L U)) := fun T U => by ring
      simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    linarith
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hsum (sq_nonneg _)

omit [DecidableEq α] in
/-- Purely rational unweighted Cauchy–Schwarz inequality on `expect Y k`. -/
lemma expect_cs (Y : Finset α) (k : ℕ) (u v : Finset α → ℚ) :
    (expect Y k (fun T => u T * v T)) ^ 2 ≤
      expect Y k (fun T => (u T) ^ 2) * expect Y k (fun T => (v T) ^ 2) := by
  unfold expect
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact Finset.sum_mul_sq_le_sq_mul_sq (Y.powersetCard k) u v

/-- Fourth-moment level-1 bound (pure rational squared form):
for any `g : Finset α → ℚ` with `0 ≤ g ≤ 1` on `Y.powersetCard k`, `d = E[g]`,
and `p = k / y ≤ 1/3`:
`(E[(g^{=1})^2])^2 * p * (1 - p)^2 ≤ d^3`. -/
theorem level1_fourth_moment_bound (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (g : Finset α → ℚ) (hlo : ∀ T ∈ Y.powersetCard k, 0 ≤ g T)
    (hhi : ∀ T ∈ Y.powersetCard k, g T ≤ 1) :
    (expect Y k (fun T => (proj1 Y k g T) ^ 2)) ^ 2 *
      q1 Y.card k * (1 - q1 Y.card k) ^ 2 ≤ (expect Y k g) ^ 3 := by
  set L := proj1 Y k g
  set E2 := expect Y k (fun T => (L T) ^ 2)
  set d := expect Y k g
  set p := q1 Y.card k
  set A2 := ∑ i ∈ Y, (level1Coeff Y k g i) ^ 2
  have hd0 : 0 ≤ d := by
    unfold d expect
    exact div_nonneg (sum_nonneg hlo) (by positivity)
  have hE2_0 : 0 ≤ E2 := by
    unfold E2 expect
    exact div_nonneg (sum_nonneg fun T _ => sq_nonneg _) (by positivity)
  by_cases hE2z : E2 = 0
  · rw [hE2z]; simp [pow_nonneg hd0]
  · have hE2pos : 0 < E2 := lt_of_le_of_ne hE2_0 (Ne.symm hE2z)
    have hsum_a : ∑ i ∈ Y, level1Coeff Y k g i = 0 :=
      sum_level1Coeff_eq_zero Y k hk (by omega) g
    have h2ge : p * (1 - p) * A2 ≤ E2 :=
      level1_second_moment_ge Y k hk hy (level1Coeff Y k g) hsum_a
    have h4le : expect Y k (fun T => (L T) ^ 4) ≤ p * A2 ^ 2 :=
      level1_fourth_moment_le Y k hk hy (level1Coeff Y k g) hsum_a
    have horth : expect Y k (fun T => g T * L T) = E2 :=
      expect_mul_proj1 Y k hk (by omega) g
    have hcs1 : E2 ^ 2 ≤ d * expect Y k (fun T => g T * (L T) ^ 2) := by
      have h := expect_weighted_cs Y k g L hlo
      rwa [horth] at h
    have hcs2 : (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 ≤
        expect Y k (fun T => (g T) ^ 2) * expect Y k (fun T => (L T) ^ 4) := by
      have h := expect_cs Y k g (fun T => (L T) ^ 2)
      have h4 : (fun T => ((L T) ^ 2) ^ 2) = (fun T => (L T) ^ 4) := by
        ext T; ring
      rwa [h4] at h
    have hgsq : expect Y k (fun T => (g T) ^ 2) ≤ d := by
      unfold d expect
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro T hT
      have h0 := hlo T hT
      have h1 := hhi T hT
      nlinarith
    have hL4_nonneg : 0 ≤ expect Y k (fun T => (L T) ^ 4) := by
      unfold expect
      exact div_nonneg (sum_nonneg fun T _ => by positivity) (by positivity)
    have hcs2' : (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 ≤ d * (p * A2 ^ 2) := by
      calc (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2
          ≤ expect Y k (fun T => (g T) ^ 2) * expect Y k (fun T => (L T) ^ 4) := hcs2
        _ ≤ d * expect Y k (fun T => (L T) ^ 4) :=
            mul_le_mul_of_nonneg_right hgsq hL4_nonneg
        _ ≤ d * (p * A2 ^ 2) := mul_le_mul_of_nonneg_left h4le hd0
    have hE4 : E2 ^ 4 ≤ d ^ 3 * p * A2 ^ 2 := by
      have hsq1 : (E2 ^ 2) ^ 2 ≤ (d * expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg E2) hcs1 2
      have hmul : d ^ 2 * (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 ≤
          d ^ 2 * (d * (p * A2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs2' (sq_nonneg d)
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (d * expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 := hsq1
        _ = d ^ 2 * (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 := by ring
        _ ≤ d ^ 2 * (d * (p * A2 ^ 2)) := hmul
        _ = d ^ 3 * p * A2 ^ 2 := by ring
    have hp0 : 0 ≤ p := q1_nonneg Y.card k
    have hp1 : 0 ≤ 1 - p := by linarith [q1_le_one_third Y.card k hy]
    have hA2_0 : 0 ≤ A2 := sum_nonneg fun i _ => sq_nonneg _
    have h2sq : (p * (1 - p) * A2) ^ 2 ≤ E2 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hp0 hp1) hA2_0) h2ge 2
    have hmul_p : E2 ^ 2 * (E2 ^ 2 * p * (1 - p) ^ 2) ≤ E2 ^ 2 * d ^ 3 := by
      calc E2 ^ 2 * (E2 ^ 2 * p * (1 - p) ^ 2)
          = E2 ^ 4 * (p * (1 - p) ^ 2) := by ring
        _ ≤ (d ^ 3 * p * A2 ^ 2) * (p * (1 - p) ^ 2) :=
            mul_le_mul_of_nonneg_right hE4 (mul_nonneg hp0 (sq_nonneg _))
        _ = d ^ 3 * (p * (1 - p) * A2) ^ 2 := by ring
        _ ≤ d ^ 3 * E2 ^ 2 := mul_le_mul_of_nonneg_left h2sq (pow_nonneg hd0 3)
        _ = E2 ^ 2 * d ^ 3 := by ring
    have hE2sq_pos : 0 < E2 ^ 2 := pow_pos hE2pos 2
    nlinarith

end Moments

end Erdos1020.Neon.StarSpectralLean

namespace Erdos1020.Neon.StarSpectralLean

open Finset

section CommonHelpers

variable {α : Type*} [DecidableEq α]

/-- Escaping edges of `F` disjoint from the `s`-set `S`. -/
def escEdges (F : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  F.filter (Disjoint S)

/-- Missing single-center `r`-edges with respect to `S` on `Fin n`. -/
def missingSingleCenter {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) (r : ℕ) :
    Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard r).filter (fun T => (T ∩ S).card = 1) \ F

/-- If the number of escaping edges is at most the number of missing single-center edges,
then `F` has size at most the `s`-center star `n.choose r - (n - s).choose r`. -/
theorem card_le_star_of_esc_le_missing {n r s : ℕ}
    (F : Finset (Finset (Fin n))) (rank : ∀ E ∈ F, E.card = r)
    (S : Finset (Fin n)) (hS : S.card = s)
    (hbal : (escEdges F S).card ≤ (missingSingleCenter F S r).card) :
    F.card ≤ n.choose r - (n - s).choose r := by
  classical
  let Y := Sᶜ
  have hy : Y.card = n - s := by dsimp [Y]; rw [card_compl, Fintype.card_fin, hS]
  have hsy : Disjoint S Y := disjoint_compl_right
  let single := ((univ : Finset (Fin n)).powersetCard r).filter (fun T => (T ∩ S).card = 1)
  let hits := (univ : Finset (Fin n)).powersetCard r \ Y.powersetCard r
  have singleHit : single ⊆ hits := by
    intro T ht
    obtain ⟨full, one⟩ := mem_filter.mp ht
    apply mem_sdiff.mpr ⟨full, ?_⟩
    intro hy'
    have dy : Disjoint T S := hsy.symm.mono_left (mem_powersetCard.mp hy').1
    rw [disjoint_iff_inter_eq_empty.mp dy, card_empty] at one
    omega
  have hh : missingSingleCenter F S r ⊆ hits \ F := fun T ht =>
    mem_sdiff.mpr ⟨singleHit (mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2⟩
  have gSub : escEdges F S ⊆ F := filter_subset _ _
  have hitSub : F \ escEdges F S ⊆ hits ∩ F := by
    intro T ht
    obtain ⟨hf, ng⟩ := mem_sdiff.mp ht
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, rank T hf⟩, ?_⟩, hf⟩
    intro h
    exact ng (mem_filter.mpr ⟨hf, hsy.mono_right (mem_powersetCard.mp h).1⟩)
  have a := card_sdiff_add_card_eq_card gSub
  have b := card_sdiff_add_card_inter hits F
  have c := card_le_card hh
  have d := card_le_card hitSub
  have count : hits.card = n.choose r - (n - s).choose r := by
    rw [show hits = _ \ _ from rfl, card_sdiff_of_subset (powersetCard_mono (subset_univ Y)),
      card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin, hy]
  omega

/-- Bijection between missing single-center `(k+1)`-sets in `S ∪ Z` and pairs `(T, i)`
with `T ∈ Z.powersetCard k`, `i ∈ S`, and `insert i T ∉ H`. -/
lemma card_single_center_holes (S Z : Finset α) (H : Finset (Finset α)) (k : ℕ)
    (apart : Disjoint S Z) :
    (((S ∪ Z).powersetCard (k + 1)).filter (fun U => (U ∩ S).card = 1) \ H).card =
      ∑ T ∈ Z.powersetCard k, (S.filter (fun i => insert i T ∉ H)).card := by
  classical
  rw [← card_sigma]
  symm
  apply card_bij (fun p _ => insert p.2 p.1)
  · intro p hp
    obtain ⟨hT, hi⟩ := mem_sigma.mp hp
    obtain ⟨hTZ, hTc⟩ := mem_powersetCard.mp hT
    obtain ⟨hiS, hnotH⟩ := mem_filter.mp hi
    have hiT : p.2 ∉ p.1 := fun h => disjoint_left.mp apart hiS (hTZ h)
    have hsub : insert p.2 p.1 ⊆ S ∪ Z :=
      insert_subset (mem_union_left Z hiS) (hTZ.trans subset_union_right)
    have hcard : (insert p.2 p.1).card = k + 1 := by rw [card_insert_of_notMem hiT, hTc]
    have hinter : insert p.2 p.1 ∩ S = {p.2} := by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hxT, hxS⟩
        · rfl
        · exact (disjoint_left.mp apart hxS (hTZ hxT)).elim
      · rintro rfl; exact ⟨Or.inl rfl, hiS⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard⟩,
      by rw [hinter, card_singleton]⟩, hnotH⟩
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨hT1, hi1⟩ := mem_sigma.mp hp1
    obtain ⟨hT2, hi2⟩ := mem_sigma.mp hp2
    have hTZ1 := (mem_powersetCard.mp hT1).1
    have hTZ2 := (mem_powersetCard.mp hT2).1
    have hiS1 := (mem_filter.mp hi1).1
    have hiS2 := (mem_filter.mp hi2).1
    have hS_eq : insert p1.2 p1.1 ∩ S = insert p2.2 p2.1 ∩ S := congrArg (· ∩ S) heq
    have h1S : insert p1.2 p1.1 ∩ S = {p1.2} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · exact fun ⟨hx, hxS⟩ => hx.elim id (fun h => (disjoint_left.mp apart hxS (hTZ1 h)).elim)
      · rintro rfl; exact ⟨Or.inl rfl, hiS1⟩
    have h2S : insert p2.2 p2.1 ∩ S = {p2.2} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · exact fun ⟨hx, hxS⟩ => hx.elim id (fun h => (disjoint_left.mp apart hxS (hTZ2 h)).elim)
      · rintro rfl; exact ⟨Or.inl rfl, hiS2⟩
    rw [h1S, h2S] at hS_eq
    have hi_eq : p1.2 = p2.2 := singleton_injective hS_eq
    have hZ_eq : insert p1.2 p1.1 ∩ Z = insert p2.2 p2.1 ∩ Z := congrArg (· ∩ Z) heq
    have h1Z : insert p1.2 p1.1 ∩ Z = p1.1 := by
      ext x; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hx, hxZ⟩ => hx.elim (fun h => (disjoint_left.mp apart (h ▸ hiS1) hxZ).elim) id,
        fun h => ⟨Or.inr h, hTZ1 h⟩⟩
    have h2Z : insert p2.2 p2.1 ∩ Z = p2.1 := by
      ext x; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hx, hxZ⟩ => hx.elim (fun h => (disjoint_left.mp apart (h ▸ hiS2) hxZ).elim) id,
        fun h => ⟨Or.inr h, hTZ2 h⟩⟩
    rw [h1Z, h2Z] at hZ_eq
    exact Sigma.ext hZ_eq (heq_of_eq hi_eq)
  · intro U hU
    obtain ⟨hUm, hUnotH⟩ := mem_sdiff.mp hU
    obtain ⟨hUpc, hU1⟩ := mem_filter.mp hUm
    obtain ⟨hUsub, hUcard⟩ := mem_powersetCard.mp hUpc
    obtain ⟨i, hi_eq⟩ := card_eq_one.mp hU1
    have hiU : i ∈ U := (mem_inter.mp (hi_eq ▸ mem_singleton_self i)).1
    have hiS : i ∈ S := (mem_inter.mp (hi_eq ▸ mem_singleton_self i)).2
    let T := U.erase i
    have hTZ : T ⊆ Z := by
      intro x hx
      obtain ⟨hne, hxU⟩ := mem_erase.mp hx
      rcases mem_union.mp (hUsub hxU) with hxS | hxZ
      · have : x ∈ U ∩ S := mem_inter.mpr ⟨hxU, hxS⟩
        rw [hi_eq, mem_singleton] at this
        exact (hne this).elim
      · exact hxZ
    have hTc : T.card = k := by rw [card_erase_of_mem hiU, hUcard]; omega
    have hrec : insert i T = U := insert_erase hiU
    refine ⟨⟨T, i⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hTZ, hTc⟩,
      mem_filter.mpr ⟨hiS, by rwa [hrec]⟩⟩, hrec⟩

/-- Matching-freeness gives the uniform pointwise lower bound `(B g)(E) ≥ 1 / s`
for every escaping `r`-edge `E ⊆ Y` when `s * k ≤ Y.card - r`. -/
lemma bipartiteOp_ge_inv_s_of_no_matching
    (S Y : Finset α) (H : Finset (Finset α)) (k r s : ℕ)
    (hs : 1 ≤ s) (hS : S.card = s) (apart : Disjoint S Y)
    (free : ¬ H.HasHypergraphMatching (s + 1))
    (E : Finset α) (hE : E ∈ H) (hEY : E ⊆ Y) (hEr : E.card = r)
    (hroom : s * k ≤ Y.card - r) :
    1 / (s : ℚ) ≤
      bipartiteOp Y k r (fun T => ((S.filter (fun i => insert i T ∉ H)).card : ℚ) / (s : ℚ)) E := by
  classical
  have hYE_card : (Y \ E).card = Y.card - r := by rw [card_sdiff_of_subset hEY, hEr]
  have hES : Disjoint E S := apart.symm.mono_left hEY
  have hcost := CliqueDeficit.StarPatch.escaping_cost S (Y \ E) H (k + 1) s (by omega) hS
    (apart.mono_right sdiff_subset) free E hE hES
    (by rw [show (Y \ E) \ E = Y \ E by ext x; simp, hYE_card]; simpa using hroom)
  rw [show (Y \ E) \ E = Y \ E by ext x; simp, Nat.add_sub_cancel, hYE_card] at hcost
  rw [card_single_center_holes S (Y \ E) H k (apart.mono_right sdiff_subset)] at hcost
  have hfilter_eq : (Y \ E).powersetCard k = (Y.powersetCard k).filter (Disjoint E) := by
    ext T
    simp only [mem_powersetCard, mem_filter, subset_sdiff, disjoint_comm]
    tauto
  rw [hfilter_eq] at hcost
  have hsum_eq : (∑ T ∈ Y.powersetCard k,
      if Disjoint E T then ((S.filter (fun i => insert i T ∉ H)).card : ℚ) / (s : ℚ) else 0) =
      ((∑ T ∈ (Y.powersetCard k).filter (Disjoint E),
        (S.filter (fun i => insert i T ∉ H)).card : ℕ) : ℚ) / (s : ℚ) := by
    rw [Nat.cast_sum, sum_div, sum_filter]
  unfold bipartiteOp
  rw [hsum_eq]
  have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
  have hDpos : (0 : ℚ) < ((Y.card - r).choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ Y.card - r by nlinarith)
  have hcostQ : ((Y.card - r).choose k : ℚ) ≤
      ((∑ T ∈ (Y.powersetCard k).filter (Disjoint E),
        (S.filter (fun i => insert i T ∉ H)).card : ℕ) : ℚ) := by
    exact_mod_cast hcost
  rw [div_div, div_le_div_iff₀ hspos (mul_pos hspos hDpos)]
  nlinarith

lemma bipartiteOp_sub_const (Y : Finset α) (k r : ℕ) (hy : k + r ≤ Y.card)
    (f : Finset α → ℚ) (c : ℚ) (E : Finset α) (hE : E ∈ Y.powersetCard r) :
    bipartiteOp Y k r (fun T => f T - c) E = bipartiteOp Y k r f E - c := by
  classical
  unfold bipartiteOp
  have hsplit : (∑ T ∈ Y.powersetCard k, if Disjoint E T then f T - c else 0) =
      (∑ T ∈ Y.powersetCard k, if Disjoint E T then f T else 0) -
      (∑ T ∈ Y.powersetCard k, if Disjoint E T then c else 0) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro T _; split_ifs <;> ring
  rw [hsplit, sub_div]
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((Y.powersetCard k).filter (Disjoint E)).card = (Y.card - r).choose k := by
    have heq : (Y.powersetCard k).filter (Disjoint E) = (Y \ E).powersetCard k := by
      ext T; simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]; tauto
    rw [heq, card_powersetCard, card_sdiff_of_subset (mem_powersetCard.mp hE).1,
      (mem_powersetCard.mp hE).2]
  rw [hcard]
  have hDne : ((Y.card - r).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ Y.card - r)).ne'
  field_simp [hDne]

lemma choose_sub_one_div (y r : ℕ) (hr : 1 ≤ r) (hry : r ≤ y) :
    (y.choose (r - 1) : ℚ) / (y.choose r : ℚ) = (r : ℚ) / ((y - r + 1 : ℕ) : ℚ) := by
  have h := Nat.choose_succ_right_eq y (r - 1)
  rw [show r - 1 + 1 = r by omega, show y - (r - 1) = y - r + 1 by omega] at h
  have hQ : (y.choose r : ℚ) * (r : ℚ) = (y.choose (r - 1) : ℚ) * ((y - r + 1 : ℕ) : ℚ) := by
    exact_mod_cast h
  have hc1 : (y.choose r : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hry).ne'
  have hc2 : ((y - r + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - r + 1 ≠ 0 by omega)
  rw [div_eq_div_iff hc1 hc2]
  linarith

lemma choose_sub_two_div (y r : ℕ) (hr : 2 ≤ r) (hry : r ≤ y) :
    (y.choose (r - 2) : ℚ) / (y.choose r : ℚ) =
      ((r * (r - 1) : ℕ) : ℚ) / (((y - r + 2) * (y - r + 1) : ℕ) : ℚ) := by
  have h1 := choose_sub_one_div y r (by omega) hry
  have h2 := choose_sub_one_div y (r - 1) (by omega) (by omega)
  rw [show r - 1 - 1 = r - 2 by omega, show y - (r - 1) + 1 = y - r + 2 by omega] at h2
  have hc : (y.choose (r - 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : r - 1 ≤ y)).ne'
  calc (y.choose (r - 2) : ℚ) / (y.choose r : ℚ)
      = ((y.choose (r - 2) : ℚ) / (y.choose (r - 1) : ℚ)) *
          ((y.choose (r - 1) : ℚ) / (y.choose r : ℚ)) := by field_simp [hc]
    _ = ((r - 1 : ℕ) : ℚ) / ((y - r + 2 : ℕ) : ℚ) * ((r : ℚ) / ((y - r + 1 : ℕ) : ℚ)) := by
        rw [h2, h1]
    _ = ((r * (r - 1) : ℕ) : ℚ) / (((y - r + 2) * (y - r + 1) : ℕ) : ℚ) := by
        rw [div_mul_div_comm, Nat.cast_mul, Nat.cast_mul, mul_comm (r : ℚ)]

end CommonHelpers

/- ## Master Pure-`ℚ` Bipartite Spectral + Fourth-Moment Theorem -/

section MasterBound

variable {α : Type*} [DecidableEq α]

/-- Purely rational squared master bound: if `∀ E ∈ G, 1 / s ≤ (B g)(E)` and the
rationalized spectral-fourth-moment inequality holds, then `β ≤ c * d`. -/
theorem bipartite_fourth_moment_master
    (Y : Finset α) (k r s : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r) (hs : 1 ≤ s)
    (hy : k + r + 1 ≤ Y.card) (hy3 : 3 * k ≤ Y.card)
    (G : Finset (Finset α)) (hG : G ⊆ Y.powersetCard r)
    (g : Finset α → ℚ) (hlo : ∀ T ∈ Y.powersetCard k, 0 ≤ g T)
    (hhi : ∀ T ∈ Y.powersetCard k, g T ≤ 1)
    (hB : ∀ E ∈ G, 1 / (s : ℚ) ≤ bipartiteOp Y k r g E)
    (c : ℚ)
    (hd_lt : (s : ℚ) * expect Y k g < 1)
    (hcond1 : sigma2Sq Y.card k r ≤ c * (1 / (s : ℚ) - expect Y k g) ^ 2)
    (hcond2 : (sigma1Sq Y.card k r) ^ 2 * expect Y k g ≤
      (c * (1 / (s : ℚ) - expect Y k g) ^ 2 - sigma2Sq Y.card k r) ^ 2 *
        q1 Y.card k * (1 - q1 Y.card k) ^ 2) :
    (G.card : ℚ) / (Y.card.choose r : ℚ) ≤ c * expect Y k g := by
  set d := expect Y k g
  set beta := (G.card : ℚ) / (Y.card.choose r : ℚ)
  set s1 := sigma1Sq Y.card k r
  set s2 := sigma2Sq Y.card k r
  set p := q1 Y.card k
  have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
  have hd0 : 0 ≤ d := by
    unfold d expect; exact div_nonneg (sum_nonneg hlo) (by positivity)
  have hmargin : 0 < 1 / (s : ℚ) - d := by
    have : d < 1 / (s : ℚ) := by
      rw [lt_div_iff₀ hspos]; linarith
    linarith
  by_cases hdz : d = 0
  · have hsum0 : ∑ T ∈ Y.powersetCard k, g T = 0 := by
      unfold d expect at hdz
      have hNne : (Y.card.choose k : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k ≤ Y.card)).ne'
      exact (div_eq_zero_iff.mp hdz).resolve_right hNne
    have hg0 : ∀ T ∈ Y.powersetCard k, g T = 0 :=
      (sum_eq_zero_iff_of_nonneg hlo).mp hsum0
    have hGe : G = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro E hEG
      have hBE := hB E hEG
      have hB0 : bipartiteOp Y k r g E = 0 := by
        unfold bipartiteOp
        have hs0 : (∑ T ∈ Y.powersetCard k, if Disjoint E T then g T else 0) = 0 := by
          apply sum_eq_zero; intro T hT; simp [hg0 T hT]
        rw [hs0, zero_div]
      have : (0 : ℚ) < 1 / (s : ℚ) := div_pos zero_lt_one hspos
      linarith
    simp [beta, hGe, hdz]
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdz)
    -- Step 1: Lower bound E_r[(B(g - d))^2] by beta * (1/s - d)^2
    have hlower : beta * (1 / (s : ℚ) - d) ^ 2 ≤
        expect Y r (fun E => (bipartiteOp Y k r (fun T => g T - d) E) ^ 2) := by
      unfold beta expect
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc (G.card : ℚ) * (1 / (s : ℚ) - d) ^ 2
          = ∑ _E ∈ G, (1 / (s : ℚ) - d) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ E ∈ G, (bipartiteOp Y k r (fun T => g T - d) E) ^ 2 := by
            apply sum_le_sum
            intro E hEG
            rw [bipartiteOp_sub_const Y k r (by omega) g d E (hG hEG)]
            have hge : 1 / (s : ℚ) - d ≤ bipartiteOp Y k r g E - d := by linarith [hB E hEG]
            exact pow_le_pow_left₀ hmargin.le hge 2
        _ ≤ ∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r (fun T => g T - d) E) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hG (fun E _ _ => sq_nonneg _)
    -- Step 2: Upper bound via bipartite_spectral_bound and projGe2 <= d
    have hspec := bipartite_spectral_bound Y k r hk hkr hy g
    have hge2 := expect_projGe2_sq_le_expect Y k hk (by omega) g hlo hhi
    set E2 := expect Y k (fun T => (proj1 Y k g T) ^ 2)
    have hE2_0 : 0 ≤ E2 := by
      unfold E2 expect; exact div_nonneg (sum_nonneg fun T _ => sq_nonneg _) (by positivity)
    have hs1_0 : 0 ≤ s1 := sigma1Sq_nonneg Y.card k r
    have hs2_0 : 0 ≤ s2 := sigma2Sq_nonneg Y.card k r
    have hcomb : beta * (1 / (s : ℚ) - d) ^ 2 ≤ s1 * E2 + s2 * d := by
      have h2 := mul_le_mul_of_nonneg_left hge2 hs2_0
      linarith
    -- Step 3: Fourth-moment bound E2^2 * p * (1 - p)^2 <= d^3
    have h4 := level1_fourth_moment_bound Y k hk hy3 g hlo hhi
    -- Step 4: Pure rational contradiction if beta > c * d
    by_contra hgt
    push Not at hgt
    have hgap_nonneg : 0 ≤ c * (1 / (s : ℚ) - d) ^ 2 - s2 := by linarith
    have hstrict : (c * (1 / (s : ℚ) - d) ^ 2 - s2) * d < s1 * E2 := by
      have hm2 : 0 < (1 / (s : ℚ) - d) ^ 2 := pow_pos hmargin 2
      have hbm : c * d * (1 / (s : ℚ) - d) ^ 2 < beta * (1 / (s : ℚ) - d) ^ 2 :=
        mul_lt_mul_of_pos_right hgt hm2
      linarith
    have hsq_lt : ((c * (1 / (s : ℚ) - d) ^ 2 - s2) * d) ^ 2 < (s1 * E2) ^ 2 := by
      have hL0 : 0 ≤ (c * (1 / (s : ℚ) - d) ^ 2 - s2) * d := mul_nonneg hgap_nonneg hd0
      nlinarith
    have hp_pos : 0 < p := by
      unfold p q1
      exact div_pos (by exact_mod_cast (show 0 < k by omega))
        (by exact_mod_cast (show 0 < Y.card by omega))
    have h1p_pos : 0 < 1 - p := by linarith [q1_le_one_third Y.card k hy3]
    have hpfac_pos : 0 < p * (1 - p) ^ 2 := mul_pos hp_pos (pow_pos h1p_pos 2)
    have hmul_lt : ((c * (1 / (s : ℚ) - d) ^ 2 - s2) * d) ^ 2 * (p * (1 - p) ^ 2) <
        (s1 * E2) ^ 2 * (p * (1 - p) ^ 2) :=
      mul_lt_mul_of_pos_right hsq_lt hpfac_pos
    have hrhs_le : (s1 * E2) ^ 2 * (p * (1 - p) ^ 2) ≤ s1 ^ 2 * d ^ 3 := by
      calc (s1 * E2) ^ 2 * (p * (1 - p) ^ 2)
          = s1 ^ 2 * (E2 ^ 2 * p * (1 - p) ^ 2) := by ring
        _ ≤ s1 ^ 2 * d ^ 3 := mul_le_mul_of_nonneg_left h4 (sq_nonneg s1)
    have hcontra : (c * (1 / (s : ℚ) - d) ^ 2 - s2) ^ 2 * p * (1 - p) ^ 2 * d ^ 2 <
        s1 ^ 2 * d * d ^ 2 := by
      have : ((c * (1 / (s : ℚ) - d) ^ 2 - s2) * d) ^ 2 * (p * (1 - p) ^ 2) =
          (c * (1 / (s : ℚ) - d) ^ 2 - s2) ^ 2 * p * (1 - p) ^ 2 * d ^ 2 := by ring
      have : s1 ^ 2 * d ^ 3 = s1 ^ 2 * d * d ^ 2 := by ring
      linarith
    have hd2_pos : 0 < d ^ 2 := pow_pos hdpos 2
    nlinarith

end MasterBound

/- ## Theorem 2.2: Universal `r`-Independent Star-Stability (`s ≥ 4`, `s = 3`, `s = 2`) -/

section Theorem22

/-- Shared reduction of Theorem 2.2 for any `(r, s, n)` and threshold `mu_max`:
given the two purely rational parameter inequalities, `|F_esc(S)| ≤ |H₁(S)|` and
`F.card ≤ n.choose r - (n - s).choose r`. -/
private theorem star_stability_of_param_ineq {n r s : ℕ}
    (hr : 3 ≤ r) (hs : 2 ≤ s) (hn : r * (s + 1) ≤ n)
    (F : Finset (Finset (Fin n))) (rank : ∀ E ∈ F, E.card = r)
    (free : ¬ F.HasHypergraphMatching (s + 1))
    (S : Finset (Fin n)) (hS : S.card = s)
    (hmu_lt : ((missingSingleCenter F S r).card : ℚ) < ((n - s).choose (r - 1) : ℚ))
    (hcond1 :
      let y := n - s
      let k := r - 1
      let d := ((missingSingleCenter F S r).card : ℚ) / ((s : ℚ) * (y.choose k : ℚ))
      let c := (s : ℚ) * (r : ℚ) / ((y - r + 1 : ℕ) : ℚ)
      sigma2Sq y k r ≤ c * (1 / (s : ℚ) - d) ^ 2)
    (hcond2 :
      let y := n - s
      let k := r - 1
      let d := ((missingSingleCenter F S r).card : ℚ) / ((s : ℚ) * (y.choose k : ℚ))
      let c := (s : ℚ) * (r : ℚ) / ((y - r + 1 : ℕ) : ℚ)
      (sigma1Sq y k r) ^ 2 * d ≤
        (c * (1 / (s : ℚ) - d) ^ 2 - sigma2Sq y k r) ^ 2 *
          q1 y k * (1 - q1 y k) ^ 2) :
    (escEdges F S).card ≤ (missingSingleCenter F S r).card ∧
      F.card ≤ n.choose r - (n - s).choose r := by
  classical
  let Y := Sᶜ
  have hy : Y.card = n - s := by dsimp [Y]; rw [card_compl, Fintype.card_fin, hS]
  have hsy : Disjoint S Y := disjoint_compl_right
  have hSUY : S ∪ Y = univ := by ext x; simp [Y]
  let k := r - 1
  have hk : 1 ≤ k := by omega
  have hkr : k ≤ r := by omega
  have hroom : s * k ≤ Y.card - r := by
    rw [hy]
    have : r * (s + 1) = s * k + s + r := by
      have : r = k + 1 := by omega
      rw [this]; ring
    omega
  have hy_big : k + r + 1 ≤ Y.card := by
    have : 2 * k ≤ s * k := Nat.mul_le_mul_right k hs
    omega
  have hy3 : 3 * k ≤ Y.card := by
    have : 2 * k ≤ s * k := Nat.mul_le_mul_right k hs
    omega
  let G := escEdges F S
  have hGsub : G ⊆ Y.powersetCard r := by
    intro E hE
    obtain ⟨hEF, hdis⟩ := mem_filter.mp hE
    refine mem_powersetCard.mpr ⟨?_, rank E hEF⟩
    intro x hx
    exact mem_compl.mpr fun hxS => disjoint_left.mp hdis hxS hx
  let g : Finset (Fin n) → ℚ :=
    fun T => ((S.filter (fun i => insert i T ∉ F)).card : ℚ) / (s : ℚ)
  have hlo : ∀ T ∈ Y.powersetCard k, 0 ≤ g T := fun T _ => by dsimp [g]; positivity
  have hhi : ∀ T ∈ Y.powersetCard k, g T ≤ 1 := by
    intro T _
    dsimp [g]
    have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
    rw [div_le_one hspos]
    exact_mod_cast (card_filter_le S _).trans hS.le
  have hB : ∀ E ∈ G, 1 / (s : ℚ) ≤ bipartiteOp Y k r g E := by
    intro E hEG
    obtain ⟨hEF, _⟩ := mem_filter.mp hEG
    exact bipartiteOp_ge_inv_s_of_no_matching S Y F k r s (by omega) hS hsy free E hEF
      (mem_powersetCard.mp (hGsub hEG)).1 (rank E hEF) hroom
  have hexpect : expect Y k g =
      ((missingSingleCenter F S r).card : ℚ) / ((s : ℚ) * ((n - s).choose k : ℚ)) := by
    unfold expect
    have hsum : (∑ T ∈ Y.powersetCard k, g T) =
        ((missingSingleCenter F S r).card : ℚ) / (s : ℚ) := by
      dsimp [g]
      rw [← sum_div, ← Nat.cast_sum]
      congr 1
      have hbij := card_single_center_holes S Y F k hsy
      rw [hSUY, show k + 1 = r by omega] at hbij
      exact_mod_cast hbij.symm
    rw [hsum, hy, div_div, mul_comm]
  let c : ℚ := (s : ℚ) * (r : ℚ) / (((n - s) - r + 1 : ℕ) : ℚ)
  have hNpos : (0 : ℚ) < ((n - s).choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - s)
  have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
  have hd_lt : (s : ℚ) * expect Y k g < 1 := by
    rw [hexpect]
    have hsimp : (s : ℚ) * (((missingSingleCenter F S r).card : ℚ) /
        ((s : ℚ) * ((n - s).choose k : ℚ))) =
        ((missingSingleCenter F S r).card : ℚ) / ((n - s).choose k : ℚ) := by
      field_simp [hspos.ne']
    rw [hsimp, div_lt_one hNpos]
    exact hmu_lt
  have hmaster := bipartite_fourth_moment_master Y k r s hk hkr (by omega) hy_big hy3
    G hGsub g hlo hhi hB c hd_lt
    (by rw [hy, hexpect]; exact hcond1)
    (by rw [hy, hexpect]; exact hcond2)
  rw [hy, hexpect] at hmaster
  have hMpos : (0 : ℚ) < ((n - s).choose r : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ n - s)
  have hratio := choose_sub_one_div (n - s) r (by omega) (by omega)
  have hrhs : c * (((missingSingleCenter F S r).card : ℚ) / ((s : ℚ) * ((n - s).choose k : ℚ))) =
      ((missingSingleCenter F S r).card : ℚ) / ((n - s).choose r : ℚ) := by
    dsimp [c]
    have hNne : ((n - s).choose k : ℚ) ≠ 0 := hNpos.ne'
    have hMne : ((n - s).choose r : ℚ) ≠ 0 := hMpos.ne'
    have hdenom : (((n - s) - r + 1 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (show (n - s) - r + 1 ≠ 0 by omega)
    have hEq : (r : ℚ) * ((n - s).choose r : ℚ) =
        (((n - s) - r + 1 : ℕ) : ℚ) * ((n - s).choose k : ℚ) := by
      rw [div_eq_div_iff hMne hdenom] at hratio
      dsimp [k]; linarith
    field_simp [hspos.ne', hNne, hMne, hdenom]
    linear_combination ((missingSingleCenter F S r).card : ℚ) * hEq
  rw [hrhs] at hmaster
  have hG_le_Q : (G.card : ℚ) ≤ ((missingSingleCenter F S r).card : ℚ) :=
    (div_le_div_iff_of_pos_right hMpos).mp hmaster
  have hG_le : (escEdges F S).card ≤ (missingSingleCenter F S r).card := by
    exact_mod_cast hG_le_Q
  exact ⟨hG_le, card_le_star_of_esc_le_missing F rank S hS hG_le⟩

/-- Helper ratio inequalities for Theorem 2.2 (`k = r - 1`, `x = y - r ≥ s * k`). -/
private lemma thm22_ratios (y r s : ℕ) (hr : 3 ≤ r) (hs : 2 ≤ s)
    (hx : s * (r - 1) ≤ y - r) :
    let k := r - 1
    let x := y - r
    let c := (s : ℚ) * (r : ℚ) / ((x + 1 : ℕ) : ℚ)
    let alpha := (s : ℚ) * (k : ℚ) / (x : ℚ)
    alpha ≤ 1 ∧
    sigma1Sq y k r = c * alpha / (s : ℚ) ^ 2 ∧
    sigma2Sq y k r ≤ sigma1Sq y k r / (s : ℚ) ^ 2 ∧
    q1 y k ≤ 1 / ((s + 1 : ℕ) : ℚ) ∧
    alpha / q1 y k ≤ (s : ℚ) + 3 / 2 := by
  set k := r - 1
  set x := y - r
  set c := (s : ℚ) * (r : ℚ) / ((x + 1 : ℕ) : ℚ)
  set alpha := (s : ℚ) * (k : ℚ) / (x : ℚ)
  have hk2 : 2 ≤ k := by omega
  have h2k : 2 * k ≤ s * k := Nat.mul_le_mul_right k hs
  have hxpos : 0 < x := by omega
  have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxpos
  have hx1Q : (0 : ℚ) < ((x + 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < x + 1 by omega)
  have hsQ : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
  have hyQ : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (show 0 < y by omega)
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have halpha_le : alpha ≤ 1 := by
    dsimp [alpha]
    rw [div_le_one hxQ]
    exact_mod_cast hx
  have hs1_eq : sigma1Sq y k r = c * alpha / (s : ℚ) ^ 2 := by
    unfold sigma1Sq
    dsimp [c, alpha]
    have hyk : y - k = x + 1 := by omega
    rw [hyk]
    have : ((x * (x + 1) : ℕ) : ℚ) = (x : ℚ) * ((x + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [this]
    push_cast
    field_simp [hxQ.ne', hx1Q.ne', hsQ.ne']
  have hs2_le : sigma2Sq y k r ≤ sigma1Sq y k r / (s : ℚ) ^ 2 := by
    have hdiv := sigma2Sq_div_sigma1Sq y k r (by omega) (by omega) (by omega)
    rw [hdiv]
    have h1 : sigma1Sq y k r * (((r - 1) * (k - 1) : ℕ) : ℚ) /
        (((y - r - 1) * (y - k - 1) : ℕ) : ℚ) =
        sigma1Sq y k r * ((((r - 1) * (k - 1) : ℕ) : ℚ) /
          (((y - r - 1) * (y - k - 1) : ℕ) : ℚ)) := by ring
    rw [h1, div_eq_mul_inv (sigma1Sq y k r), ← one_div ((s : ℚ) ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (sigma1Sq_nonneg y k r)
    have hden_pos : (0 : ℚ) < (((y - r - 1) * (y - k - 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (show 0 < y - r - 1 by omega) (show 0 < y - k - 1 by omega)
    rw [div_le_div_iff₀ hden_pos (pow_pos hsQ 2)]
    have hnat : (r - 1) * (k - 1) * (s * s) ≤ (y - r - 1) * (y - k - 1) := by
      have h1 : y - k - 1 = x := by omega
      have h2 : y - r - 1 = x - 1 := by omega
      rw [h1, h2]
      have hsk1 : s * k - 1 ≤ x - 1 := by omega
      have hleft : k * (k - 1) * (s * s) ≤ (s * k - 1) * (s * k) := by
        zify [show 1 ≤ k by omega, show 1 ≤ s * k by omega]
        have hs1 : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast (show 1 ≤ s by omega)
        nlinarith
      have hright : (s * k - 1) * (s * k) ≤ (x - 1) * x := Nat.mul_le_mul hsk1 hx
      exact hleft.trans hright
    have hQ : (((r - 1) * (k - 1) : ℕ) : ℚ) * (s : ℚ) ^ 2 ≤
        (((y - r - 1) * (y - k - 1) : ℕ) : ℚ) := by
      have : ((r - 1) * (k - 1) * (s * s) : ℕ) ≤ (y - r - 1) * (y - k - 1) := hnat
      have hcast : (((r - 1) * (k - 1) * (s * s) : ℕ) : ℚ) ≤
          (((y - r - 1) * (y - k - 1) : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at hcast ⊢
      linarith
    linarith
  have hp_le : q1 y k ≤ 1 / ((s + 1 : ℕ) : ℚ) := by
    unfold q1
    have hs1pos : (0 : ℚ) < ((s + 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < s + 1 by omega)
    rw [div_le_div_iff₀ hyQ hs1pos, one_mul]
    have hnat : k * (s + 1) ≤ y := by
      have : s * k + k + 1 ≤ y := by omega
      linarith
    exact_mod_cast hnat
  have halphap : alpha / q1 y k ≤ (s : ℚ) + 3 / 2 := by
    dsimp [alpha]; unfold q1
    have heq : (s : ℚ) * (k : ℚ) / (x : ℚ) / ((k : ℚ) / (y : ℚ)) = (s : ℚ) * (y : ℚ) / (x : ℚ) := by
      field_simp [hxQ.ne', hyQ.ne', hkQ.ne']
    rw [heq, div_le_iff₀ hxQ]
    have hyx : (y : ℚ) = (x : ℚ) + (k : ℚ) + 1 := by
      have : y = x + k + 1 := by omega
      exact_mod_cast this
    have hskx : (s : ℚ) * (k : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
    have hk2Q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    have h2 : (s : ℚ) * ((k : ℚ) + 1) ≤ (3 / 2 : ℚ) * (x : ℚ) := by
      have : 2 * ((k : ℚ) + 1) ≤ 3 * (k : ℚ) := by linarith
      have : 2 * (s : ℚ) * ((k : ℚ) + 1) ≤ 3 * ((s : ℚ) * (k : ℚ)) := by nlinarith
      nlinarith
    rw [hyx]; linarith
  exact ⟨halpha_le, hs1_eq, hs2_le, hp_le, halphap⟩

/-- **Theorem 2.2 (Universal `r`-Independent Star-Stability for `s ≥ 4`):**
For ALL `r ≥ 3`, `s ≥ 4`, `n ≥ r * (s + 1)`, any `r`-uniform `F` on `Fin n` with no
`(s + 1)`-matching, and any `s`-set `S ⊆ Fin n`:
if `6 * |H₁(S)| ≤ (n - s).choose (r - 1)`, then `|F_esc(S)| ≤ |H₁(S)|` and hence
`F.card ≤ n.choose r - (n - s).choose r`. -/
theorem universal_star_stability {n r s : ℕ}
    (hr : 3 ≤ r) (hs : 4 ≤ s) (hn : r * (s + 1) ≤ n)
    (F : Finset (Finset (Fin n))) (rank : ∀ E ∈ F, E.card = r)
    (free : ¬ F.HasHypergraphMatching (s + 1))
    (S : Finset (Fin n)) (hS : S.card = s)
    (hH1 : 6 * (missingSingleCenter F S r).card ≤ (n - s).choose (r - 1)) :
    (escEdges F S).card ≤ (missingSingleCenter F S r).card ∧
      F.card ≤ n.choose r - (n - s).choose r := by
  let y := n - s
  let k := r - 1
  let x := y - r
  have hx : s * k ≤ x := by
    dsimp [x, y, k]
    have hmul : r * (s + 1) = s * (r - 1) + s + r := by
      zify [show 1 ≤ r by omega]; ring
    omega
  have hsk4 : 4 * k ≤ s * k := Nat.mul_le_mul_right k hs
  have hky : k ≤ y := by omega
  have hypos : 0 < y := by omega
  have hNpos : (0 : ℚ) < (y.choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos hky
  have hmu_le : ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℚ) < 6)]
    have : (6 : ℚ) * ((missingSingleCenter F S r).card : ℚ) ≤ (y.choose k : ℚ) := by
      exact_mod_cast hH1
    linarith
  have hmu_lt : ((missingSingleCenter F S r).card : ℚ) < (y.choose k : ℚ) := by
    have : ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) < 1 := by linarith
    exact (div_lt_one hNpos).mp this
  obtain ⟨halpha_le, hs1_eq, hs2_le, hp_le, halphap⟩ := thm22_ratios y r s hr (by omega) hx
  set c : ℚ := (s : ℚ) * (r : ℚ) / ((x + 1 : ℕ) : ℚ)
  set alpha : ℚ := (s : ℚ) * (k : ℚ) / (x : ℚ)
  set d : ℚ := ((missingSingleCenter F S r).card : ℚ) / ((s : ℚ) * (y.choose k : ℚ))
  set mu : ℚ := (s : ℚ) * d
  set p : ℚ := q1 y k
  have hsQ : (4 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  have hspos : (0 : ℚ) < (s : ℚ) := by linarith
  have hcpos : 0 < c := by
    dsimp [c]
    exact div_pos (mul_pos hspos (by exact_mod_cast (show 0 < r by omega)))
      (by exact_mod_cast (show 0 < x + 1 by omega))
  have halpha0 : 0 ≤ alpha := by dsimp [alpha]; positivity
  have hp_pos : 0 < p := by
    unfold p q1
    exact div_pos (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hypos)
  have hmu_eq : mu = ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) := by
    dsimp [mu, d]; field_simp [hspos.ne']
  have hmu6 : mu ≤ 1 / 6 := hmu_eq ▸ hmu_le
  have hmu0 : 0 ≤ mu := by dsimp [mu, d]; positivity
  have hs2_c : sigma2Sq y k r ≤ c / (s : ℚ) ^ 4 := by
    calc sigma2Sq y k r ≤ sigma1Sq y k r / (s : ℚ) ^ 2 := hs2_le
      _ = c * alpha / (s : ℚ) ^ 4 := by rw [hs1_eq]; ring
      _ ≤ c * 1 / (s : ℚ) ^ 4 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left halpha_le hcpos.le
      _ = c / (s : ℚ) ^ 4 := by ring
  have hgap : c * (91 / 144) / (s : ℚ) ^ 2 ≤ c * (1 / (s : ℚ) - d) ^ 2 - sigma2Sq y k r := by
    have h1 : (1 / (s : ℚ) - d) ^ 2 = (1 - mu) ^ 2 / (s : ℚ) ^ 2 := by
      dsimp [mu]; field_simp [hspos.ne']
    rw [h1]
    have h1mu : (5 / 6 : ℚ) ^ 2 ≤ (1 - mu) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hmu6]) 2
    have hs4 : (1 / (s : ℚ) ^ 2) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (pow_pos hspos 2) (by norm_num : (0 : ℚ) < 16)]
      have : (4 : ℚ) ^ 2 ≤ (s : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) hsQ 2
      linarith only [this]
    have hcs0 : 0 ≤ c / (s : ℚ) ^ 2 := div_nonneg hcpos.le (sq_nonneg _)
    have h16 : c / (s : ℚ) ^ 4 ≤ c * (1 / 16) / (s : ℚ) ^ 2 := by
      have ha : c / (s : ℚ) ^ 4 = (c / (s : ℚ) ^ 2) * (1 / (s : ℚ) ^ 2) := by ring
      have hb : c * (1 / 16) / (s : ℚ) ^ 2 = (c / (s : ℚ) ^ 2) * (1 / 16) := by ring
      rw [ha, hb]; exact mul_le_mul_of_nonneg_left hs4 hcs0
    have h25 : c * (25 / 36) / (s : ℚ) ^ 2 ≤ c * ((1 - mu) ^ 2 / (s : ℚ) ^ 2) := by
      have ha : c * (25 / 36) / (s : ℚ) ^ 2 = (c / (s : ℚ) ^ 2) * (5 / 6) ^ 2 := by ring
      have hb : c * ((1 - mu) ^ 2 / (s : ℚ) ^ 2) = (c / (s : ℚ) ^ 2) * (1 - mu) ^ 2 := by ring
      rw [ha, hb]; exact mul_le_mul_of_nonneg_left h1mu hcs0
    have hcomb : c * (91 / 144) / (s : ℚ) ^ 2 =
        c * (25 / 36) / (s : ℚ) ^ 2 - c * (1 / 16) / (s : ℚ) ^ 2 := by ring
    linarith only [hcomb, h25, h16, hs2_c]
  have hcond1 : sigma2Sq y k r ≤ c * (1 / (s : ℚ) - d) ^ 2 := by
    have h0 : 0 ≤ c * (91 / 144) / (s : ℚ) ^ 2 := by positivity
    linarith only [h0, hgap]
  have hcond2 : (sigma1Sq y k r) ^ 2 * d ≤
      (c * (1 / (s : ℚ) - d) ^ 2 - sigma2Sq y k r) ^ 2 * p * (1 - p) ^ 2 := by
    have hp5 : p ≤ 1 / 5 := by
      have : 1 / ((s + 1 : ℕ) : ℚ) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < s + 1 by omega)) (by norm_num : (0 : ℚ) < 5)]
        push_cast; linarith only [hsQ]
      linarith only [hp_le, this]
    have h1p : (16 / 25 : ℚ) ≤ (1 - p) ^ 2 := by
      have : (4 / 5 : ℚ) ^ 2 ≤ (1 - p) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hp5]) 2
      linarith only [this]
    have hrhs_ge : (c / (s : ℚ) ^ 2) ^ 2 * (8281 / 32400) * p ≤
        (c * (1 / (s : ℚ) - d) ^ 2 - sigma2Sq y k r) ^ 2 * p * (1 - p) ^ 2 := by
      have hgap_sq : (c * (91 / 144) / (s : ℚ) ^ 2) ^ 2 ≤
          (c * (1 / (s : ℚ) - d) ^ 2 - sigma2Sq y k r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgap 2
      have h1 : (c * (91 / 144) / (s : ℚ) ^ 2) ^ 2 * p ≤
          (c * (1 / (s : ℚ) - d) ^ 2 - sigma2Sq y k r) ^ 2 * p :=
        mul_le_mul_of_nonneg_right hgap_sq hp_pos.le
      have hstep : (c * (91 / 144) / (s : ℚ) ^ 2) ^ 2 * p * (16 / 25) ≤
          (c * (1 / (s : ℚ) - d) ^ 2 - sigma2Sq y k r) ^ 2 * p * (1 - p) ^ 2 :=
        mul_le_mul h1 h1p (by norm_num) (mul_nonneg (sq_nonneg _) hp_pos.le)
      have hid : (c * (91 / 144) / (s : ℚ) ^ 2) ^ 2 * p * (16 / 25) =
          (c / (s : ℚ) ^ 2) ^ 2 * (8281 / 32400) * p := by ring
      linarith only [hstep, hid]
    have hlhs_le : (sigma1Sq y k r) ^ 2 * d ≤ (c / (s : ℚ) ^ 2) ^ 2 * (11 / 48) * p := by
      rw [hs1_eq]
      have hrewrite : (c * alpha / (s : ℚ) ^ 2) ^ 2 * d =
          (c / (s : ℚ) ^ 2) ^ 2 * (alpha * (alpha / p) * (mu / (s : ℚ))) * p := by
        dsimp [mu]; field_simp [hspos.ne', hp_pos.ne']
      rw [hrewrite]
      have hap : alpha * (alpha / p) ≤ (s : ℚ) + 3 / 2 := by
        calc alpha * (alpha / p) ≤ 1 * (alpha / p) :=
              mul_le_mul_of_nonneg_right halpha_le (div_nonneg halpha0 hp_pos.le)
          _ = alpha / p := one_mul _
          _ ≤ (s : ℚ) + 3 / 2 := halphap
      have hmus : ((s : ℚ) + 3 / 2) * (mu / (s : ℚ)) ≤ 11 / 48 := by
        have h1 : ((s : ℚ) + 3 / 2) / (s : ℚ) ≤ 11 / 8 := by
          rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℚ) < 8)]; linarith only [hsQ]
        have h2 : ((s : ℚ) + 3 / 2) * (mu / (s : ℚ)) = (((s : ℚ) + 3 / 2) / (s : ℚ)) * mu := by ring
        rw [h2]
        have h3 : (((s : ℚ) + 3 / 2) / (s : ℚ)) * mu ≤ (11 / 8) * (1 / 6) :=
          mul_le_mul h1 hmu6 hmu0 (by norm_num)
        linarith only [h3]
      have hprod : alpha * (alpha / p) * (mu / (s : ℚ)) ≤ 11 / 48 := by
        have h1 : alpha * (alpha / p) * (mu / (s : ℚ)) ≤ ((s : ℚ) + 3 / 2) * (mu / (s : ℚ)) :=
          mul_le_mul_of_nonneg_right hap (div_nonneg hmu0 hspos.le)
        linarith only [h1, hmus]
      have hfac0 : 0 ≤ (c / (s : ℚ) ^ 2) ^ 2 * p := mul_nonneg (sq_nonneg _) hp_pos.le
      calc (c / (s : ℚ) ^ 2) ^ 2 * (alpha * (alpha / p) * (mu / (s : ℚ))) * p
          = (c / (s : ℚ) ^ 2) ^ 2 * p * (alpha * (alpha / p) * (mu / (s : ℚ))) := by ring
        _ ≤ (c / (s : ℚ) ^ 2) ^ 2 * p * (11 / 48) := mul_le_mul_of_nonneg_left hprod hfac0
        _ = (c / (s : ℚ) ^ 2) ^ 2 * (11 / 48) * p := by ring
    have hnum : (11 / 48 : ℚ) ≤ 8281 / 32400 := by norm_num
    have hfac0 : 0 ≤ (c / (s : ℚ) ^ 2) ^ 2 * p := mul_nonneg (sq_nonneg _) hp_pos.le
    have hmid : (c / (s : ℚ) ^ 2) ^ 2 * (11 / 48) * p ≤
        (c / (s : ℚ) ^ 2) ^ 2 * (8281 / 32400) * p := by
      have := mul_le_mul_of_nonneg_left hnum hfac0
      linarith only [this]
    linarith only [hlhs_le, hmid, hrhs_ge]
  exact star_stability_of_param_ineq hr (by omega) hn F rank free S hS hmu_lt hcond1 hcond2

/-- **Theorem 2.2 (`s = 3` version):**
For ALL `r ≥ 3`, `n ≥ 4 * r`, any `r`-uniform `F` on `Fin n` with no `4`-matching,
and any `3`-set `S ⊆ Fin n`:
if `7 * |H₁(S)| ≤ (n - 3).choose (r - 1)`, then `|F_esc(S)| ≤ |H₁(S)|` and hence
`F.card ≤ n.choose r - (n - 3).choose r`. -/
theorem universal_star_stability_s3 {n r : ℕ}
    (hr : 3 ≤ r) (hn : r * 4 ≤ n)
    (F : Finset (Finset (Fin n))) (rank : ∀ E ∈ F, E.card = r)
    (free : ¬ F.HasHypergraphMatching 4)
    (S : Finset (Fin n)) (hS : S.card = 3)
    (hH1 : 7 * (missingSingleCenter F S r).card ≤ (n - 3).choose (r - 1)) :
    (escEdges F S).card ≤ (missingSingleCenter F S r).card ∧
      F.card ≤ n.choose r - (n - 3).choose r := by
  let y := n - 3
  let k := r - 1
  let x := y - r
  have hx : 3 * k ≤ x := by dsimp [x, y, k]; omega
  have hNpos : (0 : ℚ) < (y.choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ y)
  have hmu_le : ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℚ) < 7)]
    have : (7 : ℚ) * ((missingSingleCenter F S r).card : ℚ) ≤ (y.choose k : ℚ) := by
      exact_mod_cast hH1
    linarith
  have hmu_lt : ((missingSingleCenter F S r).card : ℚ) < (y.choose k : ℚ) := by
    have : ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) < 1 := by linarith
    exact (div_lt_one hNpos).mp this
  obtain ⟨halpha_le, hs1_eq, hs2_le, hp_le, halphap⟩ := thm22_ratios y r 3 hr (by omega) hx
  set c : ℚ := ((3 : ℕ) : ℚ) * (r : ℚ) / ((x + 1 : ℕ) : ℚ)
  set alpha : ℚ := ((3 : ℕ) : ℚ) * (k : ℚ) / (x : ℚ)
  set d : ℚ := ((missingSingleCenter F S r).card : ℚ) / (((3 : ℕ) : ℚ) * (y.choose k : ℚ))
  set mu : ℚ := (3 : ℚ) * d
  set p : ℚ := q1 y k
  have hcpos : 0 < c := by
    dsimp [c]; exact div_pos (by exact_mod_cast (show 0 < 3 * r by omega))
      (by exact_mod_cast (show 0 < x + 1 by omega))
  have halpha0 : 0 ≤ alpha := by dsimp [alpha]; positivity
  have hp_pos : 0 < p := by
    unfold p q1
    exact div_pos (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast (show 0 < y by omega))
  have hmu_eq : mu = ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) := by
    dsimp [mu, d]; ring
  have hmu7 : mu ≤ 1 / 7 := hmu_eq ▸ hmu_le
  have hmu0 : 0 ≤ mu := by dsimp [mu, d]; positivity
  have hs2_c : sigma2Sq y k r ≤ c / 81 := by
    have hs2' : sigma2Sq y k r ≤ sigma1Sq y k r / 9 := by
      have h := hs2_le; norm_num at h; exact h
    have hs1' : sigma1Sq y k r = c * alpha / 9 := by
      have h := hs1_eq; norm_num at h; exact h
    have hal' : alpha ≤ 1 := halpha_le
    calc sigma2Sq y k r ≤ sigma1Sq y k r / 9 := hs2'
      _ = c * alpha / 81 := by rw [hs1']; ring
      _ ≤ c * 1 / 81 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hal' hcpos.le
      _ = c / 81 := by ring
  have hgap : c * (275 / 441) / 9 ≤ c * (1 / 3 - d) ^ 2 - sigma2Sq y k r := by
    have h1 : (1 / 3 - d) ^ 2 = (1 - mu) ^ 2 / 9 := by dsimp [mu]; ring
    rw [h1]
    have h1mu : (6 / 7 : ℚ) ^ 2 ≤ (1 - mu) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hmu7]) 2
    have h2 : c * (36 / 49) / 9 ≤ c * ((1 - mu) ^ 2 / 9) := by
      have ha : c * (36 / 49) / 9 = (c / 9) * (6 / 7) ^ 2 := by ring
      have hb : c * ((1 - mu) ^ 2 / 9) = (c / 9) * (1 - mu) ^ 2 := by ring
      rw [ha, hb]; exact mul_le_mul_of_nonneg_left h1mu (by positivity)
    have hcomb : c * (275 / 441) / 9 = c * (36 / 49) / 9 - c / 81 := by ring
    linarith only [hcomb, h2, hs2_c]
  have hcond1 : sigma2Sq y k r ≤ c * (1 / ((3 : ℕ) : ℚ) - d) ^ 2 := by
    norm_num; linarith only [hgap, show (0 : ℚ) ≤ c * (275 / 441) / 9 by positivity]
  have hcond2 : (sigma1Sq y k r) ^ 2 * d ≤
      (c * (1 / ((3 : ℕ) : ℚ) - d) ^ 2 - sigma2Sq y k r) ^ 2 * p * (1 - p) ^ 2 := by
    norm_num
    have hp4 : p ≤ 1 / 4 := by have h := hp_le; norm_num at h; exact h
    have h1p : (9 / 16 : ℚ) ≤ (1 - p) ^ 2 := by
      have : (3 / 4 : ℚ) ^ 2 ≤ (1 - p) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hp4]) 2
      linarith only [this]
    have hrhs_ge : (c / 9) ^ 2 * (75625 / 345744) * p ≤
        (c * (3⁻¹ - d) ^ 2 - sigma2Sq y k r) ^ 2 * p * (1 - p) ^ 2 := by
      have hgap' : c * (275 / 441) / 9 ≤ c * (3⁻¹ - d) ^ 2 - sigma2Sq y k r := by
        simpa [one_div] using hgap
      have hgap_sq : (c * (275 / 441) / 9) ^ 2 ≤ (c * (3⁻¹ - d) ^ 2 - sigma2Sq y k r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgap' 2
      have h1 := mul_le_mul_of_nonneg_right hgap_sq hp_pos.le
      have hstep := mul_le_mul h1 h1p (by norm_num) (mul_nonneg (sq_nonneg _) hp_pos.le)
      have hid : (c * (275 / 441) / 9) ^ 2 * p * (9 / 16) =
          (c / 9) ^ 2 * (75625 / 345744) * p := by ring
      linarith only [hstep, hid]
    have hlhs_le : (sigma1Sq y k r) ^ 2 * d ≤ (c / 9) ^ 2 * (3 / 14) * p := by
      have hs1' : sigma1Sq y k r = c * alpha / 9 := by
        have h := hs1_eq; norm_num at h; exact h
      rw [hs1']
      have hrewrite : (c * alpha / 9) ^ 2 * d =
          (c / 9) ^ 2 * (alpha * (alpha / p) * (mu / 3)) * p := by
        dsimp [mu]; field_simp [hp_pos.ne']
      rw [hrewrite]
      have hap : alpha * (alpha / p) ≤ 9 / 2 := by
        have h1 : alpha / p ≤ 9 / 2 := by have h := halphap; norm_num at h; exact h
        calc alpha * (alpha / p) ≤ 1 * (alpha / p) :=
              mul_le_mul_of_nonneg_right halpha_le (div_nonneg halpha0 hp_pos.le)
          _ ≤ 9 / 2 := by linarith only [h1]
      have hprod : alpha * (alpha / p) * (mu / 3) ≤ 3 / 14 := by
        have h1 : alpha * (alpha / p) * (mu / 3) ≤ (9 / 2) * (1 / 21) :=
          mul_le_mul hap (by linarith only [hmu7]) (by linarith only [hmu0]) (by norm_num)
        linarith only [h1]
      have hfac0 : 0 ≤ (c / 9) ^ 2 * p := mul_nonneg (sq_nonneg _) hp_pos.le
      calc (c / 9) ^ 2 * (alpha * (alpha / p) * (mu / 3)) * p
          = (c / 9) ^ 2 * p * (alpha * (alpha / p) * (mu / 3)) := by ring
        _ ≤ (c / 9) ^ 2 * p * (3 / 14) := mul_le_mul_of_nonneg_left hprod hfac0
        _ = (c / 9) ^ 2 * (3 / 14) * p := by ring
    have hnum : (3 / 14 : ℚ) ≤ 75625 / 345744 := by norm_num
    have hfac0 : 0 ≤ (c / 9) ^ 2 * p := mul_nonneg (sq_nonneg _) hp_pos.le
    have hmid : (c / 9) ^ 2 * (3 / 14) * p ≤ (c / 9) ^ 2 * (75625 / 345744) * p := by
      have := mul_le_mul_of_nonneg_left hnum hfac0
      linarith only [this]
    linarith only [hlhs_le, hmid, hrhs_ge]
  exact star_stability_of_param_ineq hr (by omega) hn F rank free S hS hmu_lt hcond1 hcond2

/-- **Theorem 2.2 (`s = 2` version):**
For ALL `r ≥ 3`, `n ≥ 3 * r`, any `r`-uniform `F` on `Fin n` with no `3`-matching,
and any `2`-set `S ⊆ Fin n`:
if `11 * |H₁(S)| ≤ (n - 2).choose (r - 1)`, then `|F_esc(S)| ≤ |H₁(S)|` and hence
`F.card ≤ n.choose r - (n - 2).choose r`. -/
theorem universal_star_stability_s2 {n r : ℕ}
    (hr : 3 ≤ r) (hn : r * 3 ≤ n)
    (F : Finset (Finset (Fin n))) (rank : ∀ E ∈ F, E.card = r)
    (free : ¬ F.HasHypergraphMatching 3)
    (S : Finset (Fin n)) (hS : S.card = 2)
    (hH1 : 11 * (missingSingleCenter F S r).card ≤ (n - 2).choose (r - 1)) :
    (escEdges F S).card ≤ (missingSingleCenter F S r).card ∧
      F.card ≤ n.choose r - (n - 2).choose r := by
  let y := n - 2
  let k := r - 1
  let x := y - r
  have hx : 2 * k ≤ x := by dsimp [x, y, k]; omega
  have hNpos : (0 : ℚ) < (y.choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ y)
  have hmu_le : ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) ≤ 1 / 11 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℚ) < 11)]
    have : (11 : ℚ) * ((missingSingleCenter F S r).card : ℚ) ≤ (y.choose k : ℚ) := by
      exact_mod_cast hH1
    linarith
  have hmu_lt : ((missingSingleCenter F S r).card : ℚ) < (y.choose k : ℚ) := by
    have : ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) < 1 := by linarith
    exact (div_lt_one hNpos).mp this
  obtain ⟨halpha_le, hs1_eq, hs2_le, hp_le, _⟩ := thm22_ratios y r 2 hr le_rfl hx
  set c : ℚ := ((2 : ℕ) : ℚ) * (r : ℚ) / ((x + 1 : ℕ) : ℚ)
  set alpha : ℚ := ((2 : ℕ) : ℚ) * (k : ℚ) / (x : ℚ)
  set d : ℚ := ((missingSingleCenter F S r).card : ℚ) / (((2 : ℕ) : ℚ) * (y.choose k : ℚ))
  set mu : ℚ := (2 : ℚ) * d
  set p : ℚ := q1 y k
  have hcpos : 0 < c := by
    dsimp [c]; exact div_pos (by exact_mod_cast (show 0 < 2 * r by omega))
      (by exact_mod_cast (show 0 < x + 1 by omega))
  have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hyQ : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (show 0 < y by omega)
  have hp_pos : 0 < p := by
    unfold p q1; exact div_pos (by linarith only [hkQ]) hyQ
  have h1p_pos : 0 < 1 - p := by
    have hp3 : p ≤ 1 / 3 := by have h := hp_le; norm_num at h; exact h
    linarith only [hp3]
  have hmu_eq : mu = ((missingSingleCenter F S r).card : ℚ) / (y.choose k : ℚ) := by
    dsimp [mu, d]; ring
  have hmu11 : mu ≤ 1 / 11 := hmu_eq ▸ hmu_le
  have hs2_c : sigma2Sq y k r ≤ c / 16 := by
    have hs2' : sigma2Sq y k r ≤ sigma1Sq y k r / 4 := by
      have h := hs2_le; norm_num at h; exact h
    have hs1' : sigma1Sq y k r = c * alpha / 4 := by
      have h := hs1_eq; norm_num at h; exact h
    have hal' : alpha ≤ 1 := halpha_le
    calc sigma2Sq y k r ≤ sigma1Sq y k r / 4 := hs2'
      _ = c * alpha / 16 := by rw [hs1']; ring
      _ ≤ c * 1 / 16 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hal' hcpos.le
      _ = c / 16 := by ring
  have hgap : c * (279 / 484) / 4 ≤ c * (1 / 2 - d) ^ 2 - sigma2Sq y k r := by
    have h1 : (1 / 2 - d) ^ 2 = (1 - mu) ^ 2 / 4 := by dsimp [mu]; ring
    rw [h1]
    have h1mu : (10 / 11 : ℚ) ^ 2 ≤ (1 - mu) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hmu11]) 2
    have h2 : c * (100 / 121) / 4 ≤ c * ((1 - mu) ^ 2 / 4) := by
      have ha : c * (100 / 121) / 4 = (c / 4) * (10 / 11) ^ 2 := by ring
      have hb : c * ((1 - mu) ^ 2 / 4) = (c / 4) * (1 - mu) ^ 2 := by ring
      rw [ha, hb]; exact mul_le_mul_of_nonneg_left h1mu (by positivity)
    have hcomb : c * (279 / 484) / 4 = c * (100 / 121) / 4 - c / 16 := by ring
    linarith only [hcomb, h2, hs2_c]
  have hcond1 : sigma2Sq y k r ≤ c * (1 / ((2 : ℕ) : ℚ) - d) ^ 2 := by
    norm_num; linarith only [hgap, show (0 : ℚ) ≤ c * (279 / 484) / 4 by positivity]
  -- Sharp polynomial bound: alpha^2 / (p * (1 - p)^2) <= 343 / 50 for all k >= 2, x >= 2k
  have hsharp : alpha ^ 2 ≤ (343 / 50 : ℚ) * p * (1 - p) ^ 2 := by
    have hyx : (y : ℚ) = (x : ℚ) + (k : ℚ) + 1 := by
      have : y = x + k + 1 := by omega
      exact_mod_cast this
    have h1p_eq : 1 - p = ((x : ℚ) + 1) / (y : ℚ) := by
      unfold p q1; rw [hyx]; field_simp [show (x : ℚ) + (k : ℚ) + 1 ≠ 0 by linarith only [hxQ, hkQ]]; ring
    dsimp [alpha]; unfold p q1 at h1p_eq ⊢
    rw [h1p_eq]
    have hden_pos : 0 < (x : ℚ) ^ 2 * (y : ℚ) ^ 3 := by positivity
    have hpoly : 50 * (4 * (k : ℚ) ^ 2 * (y : ℚ) ^ 3) ≤
        343 * (k : ℚ) * (x : ℚ) ^ 2 * ((x : ℚ) + 1) ^ 2 := by
      have hx2k : 2 * (k : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      set t : ℚ := (x : ℚ) - 2 * (k : ℚ)
      have ht : 0 ≤ t := by dsimp [t]; linarith only [hx2k]
      have hx_eq : (x : ℚ) = 2 * (k : ℚ) + t := by dsimp [t]; ring
      have hy_eq : (y : ℚ) = 3 * (k : ℚ) + 1 + t := by rw [hyx, hx_eq]; ring
      rw [hx_eq, hy_eq]
      set u : ℚ := (k : ℚ) - 2
      have hu : 0 ≤ u := by dsimp [u]; linarith only [hkQ]
      have hk_eq : (k : ℚ) = u + 2 := by dsimp [u]; ring
      rw [hk_eq]
      have hdiff :
          343 * (u + 2) * (2 * (u + 2) + t) ^ 2 * (2 * (u + 2) + t + 1) ^ 2 -
          50 * (4 * (u + 2) ^ 2 * (3 * (u + 2) + 1 + t) ^ 3) =
          u * 3920 + u * t * 237104 + u * t ^ 2 * 91591 + u * t ^ 3 * 10862 + u * t ^ 4 * 343 +
          u ^ 2 * 6384 + u ^ 2 * t * 162388 + u ^ 2 * t ^ 2 * 42108 + u ^ 2 * t ^ 3 * 2544 +
          u ^ 3 * 3796 + u ^ 3 * t * 49240 + u ^ 3 * t ^ 2 * 6432 +
          u ^ 4 * 968 + u ^ 4 * t * 5576 + u ^ 5 * 88 +
          t * 129360 + t ^ 2 * 66206 + t ^ 3 * 11548 + t ^ 4 * 686 := by ring
      have hpos : 0 ≤
          u * 3920 + u * t * 237104 + u * t ^ 2 * 91591 + u * t ^ 3 * 10862 + u * t ^ 4 * 343 +
          u ^ 2 * 6384 + u ^ 2 * t * 162388 + u ^ 2 * t ^ 2 * 42108 + u ^ 2 * t ^ 3 * 2544 +
          u ^ 3 * 3796 + u ^ 3 * t * 49240 + u ^ 3 * t ^ 2 * 6432 +
          u ^ 4 * 968 + u ^ 4 * t * 5576 + u ^ 5 * 88 +
          t * 129360 + t ^ 2 * 66206 + t ^ 3 * 11548 + t ^ 4 * 686 := by positivity
      linarith only [hdiff, hpos]
    have hmul : (((2 : ℕ) : ℚ) * (k : ℚ) / (x : ℚ)) ^ 2 * ((x : ℚ) ^ 2 * (y : ℚ) ^ 3) =
        4 * (k : ℚ) ^ 2 * (y : ℚ) ^ 3 := by push_cast; field_simp [hxQ.ne']; ring
    have hmulR : ((343 / 50 : ℚ) * ((k : ℚ) / (y : ℚ)) * (((x : ℚ) + 1) / (y : ℚ)) ^ 2) *
        ((x : ℚ) ^ 2 * (y : ℚ) ^ 3) =
        (343 / 50 : ℚ) * (k : ℚ) * (x : ℚ) ^ 2 * ((x : ℚ) + 1) ^ 2 := by
      field_simp [hyQ.ne']
    have hle : (((2 : ℕ) : ℚ) * (k : ℚ) / (x : ℚ)) ^ 2 * ((x : ℚ) ^ 2 * (y : ℚ) ^ 3) ≤
        ((343 / 50 : ℚ) * ((k : ℚ) / (y : ℚ)) * (((x : ℚ) + 1) / (y : ℚ)) ^ 2) *
        ((x : ℚ) ^ 2 * (y : ℚ) ^ 3) := by
      rw [hmul, hmulR]; linarith only [hpoly]
    exact le_of_mul_le_mul_right hle hden_pos
  have hcond2 : (sigma1Sq y k r) ^ 2 * d ≤
      (c * (1 / ((2 : ℕ) : ℚ) - d) ^ 2 - sigma2Sq y k r) ^ 2 * p * (1 - p) ^ 2 := by
    norm_num
    have hgap' : c * (279 / 484) / 4 ≤ c * (2⁻¹ - d) ^ 2 - sigma2Sq y k r := by
      simpa [one_div] using hgap
    have hgap_sq : (c * (279 / 484) / 4) ^ 2 ≤ (c * (2⁻¹ - d) ^ 2 - sigma2Sq y k r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap' 2
    have hpfac : 0 ≤ p * (1 - p) ^ 2 := mul_nonneg hp_pos.le (sq_nonneg _)
    have hrhs_ge : (c / 4) ^ 2 * (77841 / 234256) * (p * (1 - p) ^ 2) ≤
        (c * (2⁻¹ - d) ^ 2 - sigma2Sq y k r) ^ 2 * p * (1 - p) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hgap_sq hpfac
      have hid1 : (c * (279 / 484) / 4) ^ 2 * (p * (1 - p) ^ 2) =
          (c / 4) ^ 2 * (77841 / 234256) * (p * (1 - p) ^ 2) := by ring
      have hid2 : (c * (2⁻¹ - d) ^ 2 - sigma2Sq y k r) ^ 2 * (p * (1 - p) ^ 2) =
          (c * (2⁻¹ - d) ^ 2 - sigma2Sq y k r) ^ 2 * p * (1 - p) ^ 2 := by ring
      linarith only [h1, hid1, hid2]
    have hlhs_le : (sigma1Sq y k r) ^ 2 * d ≤ (c / 4) ^ 2 * (343 / 1100) * (p * (1 - p) ^ 2) := by
      have hs1' : sigma1Sq y k r = c * alpha / 4 := by
        have h := hs1_eq; norm_num at h; exact h
      rw [hs1']
      have hd_le : d ≤ 1 / 22 := by dsimp [mu] at hmu11; linarith only [hmu11]
      have hd0 : 0 ≤ d := by dsimp [d]; positivity
      have h1 : (c * alpha / 4) ^ 2 * d = (c / 4) ^ 2 * (alpha ^ 2 * d) := by ring
      rw [h1]
      have h2 : alpha ^ 2 * d ≤ (343 / 1100) * (p * (1 - p) ^ 2) := by
        calc alpha ^ 2 * d ≤ ((343 / 50) * p * (1 - p) ^ 2) * d :=
              mul_le_mul_of_nonneg_right hsharp hd0
          _ ≤ ((343 / 50) * p * (1 - p) ^ 2) * (1 / 22) :=
              mul_le_mul_of_nonneg_left hd_le (by positivity)
          _ = (343 / 1100) * (p * (1 - p) ^ 2) := by ring
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (c / 4))
      linarith only [h3]
    have hnum : (343 / 1100 : ℚ) ≤ 77841 / 234256 := by norm_num
    have hfac0 : 0 ≤ (c / 4) ^ 2 * (p * (1 - p) ^ 2) := mul_nonneg (sq_nonneg _) hpfac
    have hmid : (c / 4) ^ 2 * (343 / 1100) * (p * (1 - p) ^ 2) ≤
        (c / 4) ^ 2 * (77841 / 234256) * (p * (1 - p) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hnum hfac0
      linarith only [this]
    linarith only [hlhs_le, hmid, hrhs_ge]
  exact star_stability_of_param_ineq hr le_rfl hn F rank free S hS hmu_lt hcond1 hcond2

end Theorem22

/- ## 1-Escape Floor (3-Line Corollary of `StarPatch.escaping_cost`) -/

end Erdos1020.Neon.StarSpectralLean

namespace Erdos1020.Uniform
open Finset

variable {α : Type*} [LinearOrder α]

/-- Monotonicity under moving a single entry to the right. -/
def MovesRight (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) : Prop :=
  ∀ T ⊆ Y, T.card + 1 = k → ∀ i ∈ Y, ∀ j ∈ Y, i < j → i ∉ T → j ∉ T →
    f (insert i T) ≤ f (insert j T)

private lemma split_sum (Y : Finset α) (a : α) (ha : a ∉ Y) (k : ℕ)
    (f : Finset α → ℚ) :
    ∑ T ∈ (insert a Y).powersetCard (k+1), f T =
      (∑ T ∈ Y.powersetCard (k+1), f T) + ∑ T ∈ Y.powersetCard k, f (insert a T) := by
  have hd : Disjoint (Y.powersetCard (k+1)) ((Y.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro T hT hTa
    obtain ⟨S, _, rfl⟩ := mem_image.mp hTa
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self _ _))
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image]
  intro U hU V hV he
  have hua : a ∉ U := fun h => ha ((mem_powersetCard.mp hU).1 h)
  have hva : a ∉ V := fun h => ha ((mem_powersetCard.mp hV).1 h)
  simpa only [erase_insert hua, erase_insert hva] using congrArg (fun S : Finset α => S.erase a) he

private lemma adjoining_largest (Y : Finset α) (a : α) (ha : ∀ x ∈ Y, x < a) (k : ℕ)
    (f : Finset α → ℚ) (hf : MovesRight (insert a Y) (k+1) f) :
    (Y.card.choose k : ℚ) * ∑ T ∈ Y.powersetCard (k+1), f T ≤
      (Y.card.choose (k+1) : ℚ) * ∑ U ∈ Y.powersetCard k, f (insert a U) := by
  have hna : a ∉ Y := fun h => lt_irrefl _ (ha a h)
  have hle : ∀ T ∈ Y.powersetCard (k+1), ∀ U ∈ Y.powersetCard k, U ⊆ T →
      f T ≤ f (insert a U) := by
    intro T hT U hU hUT
    obtain ⟨hTy,hTk⟩ := mem_powersetCard.mp hT
    obtain ⟨hUy,hUk⟩ := mem_powersetCard.mp hU
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (T \ U).card = 1 by
      rw [card_sdiff_of_subset hUT, hTk, hUk, Nat.add_sub_cancel_left])
    obtain ⟨hiT,hiU⟩ := mem_sdiff.mp (show i ∈ T \ U by rw [hi]; exact mem_singleton_self i)
    have hiY := hTy hiT
    have eq : insert i U = T := by
      apply eq_of_subset_of_card_le (insert_subset hiT hUT)
      rw [card_insert_of_notMem hiU, hUk, hTk]
    have h := hf U (hUy.trans (subset_insert _ _)) (by rw [hUk])
      i (mem_insert_of_mem hiY) a (mem_insert_self _ _) (ha i hiY) hiU (fun h => hna (hUy h))
    rwa [eq] at h
  have hmain :
      ((k+1 : ℕ) : ℚ) * (∑ T ∈ Y.powersetCard (k+1), f T) ≤
      ((Y.card - k : ℕ) : ℚ) * ∑ U ∈ Y.powersetCard k, f (insert a U) := by
    calc
      _ = ∑ T ∈ Y.powersetCard (k+1), ∑ U ∈ Y.powersetCard k,
            if U ⊆ T then f T else 0 := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro T hT
        obtain ⟨hTy,hTk⟩ := mem_powersetCard.mp hT
        have eq : (Y.powersetCard k).filter (· ⊆ T) = T.powersetCard k := by
          ext U
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hTy,h.2⟩,h.1⟩⟩
        rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_powersetCard, hTk,
          Nat.choose_succ_self_right]
      _ ≤ ∑ T ∈ Y.powersetCard (k+1), ∑ U ∈ Y.powersetCard k,
            if U ⊆ T then f (insert a U) else 0 := by
        refine sum_le_sum fun T hT => sum_le_sum fun U hU => ?_
        split
        · exact hle T hT U hU ‹_›
        · exact le_rfl
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl ?_
        intro U hU
        obtain ⟨hUy,hUk⟩ := mem_powersetCard.mp hU
        rw [← sum_filter, sum_const, nsmul_eq_mul,
          card_filter_powersetCard_subset U Y _ hUy (by omega), hUk,
          Nat.add_sub_cancel_left, Nat.choose_one_right]
  have eq : (Y.card.choose k : ℚ) * ((Y.card - k : ℕ) : ℚ) =
      (Y.card.choose (k+1) : ℚ) * ((k+1 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.choose_succ_right_eq Y.card k).symm
  apply le_of_mul_le_mul_left _ (show 0 < ((k+1 : ℕ) : ℚ) by positivity)
  rw [mul_left_comm, mul_left_comm _ (Y.card.choose (k+1) : ℚ)]
  refine (mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ (Y.card.choose k : ℚ))).trans ?_
  rw [← mul_assoc, eq, mul_assoc]

private lemma mix {a b x y z X Y Z : ℚ} (ha : 0 < a) (hb : 0 < b)
    (h : x*y ≤ a*z) (h' : X*Y ≤ b*Z) (hX : b*x ≤ a*X) (hY : b*y ≤ a*Y) :
    (x+X)*(y+Y) ≤ (a+b)*(z+Z) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ b*(a+b) by positivity),
    mul_le_mul_of_nonneg_left h' (show 0 ≤ a*(a+b) by positivity),
    mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)]

lemma MovesRight.small {Y : Finset α} {a : α} {k : ℕ} {f : Finset α → ℚ}
    (hf : MovesRight (insert a Y) k f) : MovesRight Y k f := by
  intro T hT ht i hi j hj
  exact hf T (hT.trans (subset_insert _ _)) ht i (mem_insert_of_mem hi)
    j (mem_insert_of_mem hj)

lemma MovesRight.big {Y : Finset α} {a : α} {k : ℕ} {f : Finset α → ℚ}
    (hf : MovesRight (insert a Y) (k+1) f) (ha : a ∉ Y) :
    MovesRight Y k (fun T => f (insert a T)) := by
  intro T hT ht i hi j hj hij hiT hjT
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have hja : j ≠ a := fun h => ha (h ▸ hj)
  have h := hf (insert a T) (insert_subset_insert a hT)
    (by rw [card_insert_of_notMem (show a ∉ T from fun h => ha (hT h)),ht])
    i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    (by simp only [mem_insert, hia, hiT, or_self, not_false_eq_true])
    (by simp only [mem_insert, hja, hjT, or_self, not_false_eq_true])
  simpa only [insert_comm i a, insert_comm j a] using h

/-- Positive association on a uniform layer under the sorted order. -/
theorem layer_association (Y : Finset α) (k : ℕ) (hk : k ≤ Y.card)
    (f g : Finset α → ℚ) (hf : MovesRight Y k f) (hg : MovesRight Y k g) :
    (∑ T ∈ Y.powersetCard k, f T) * (∑ T ∈ Y.powersetCard k, g T) ≤
    (Y.card.choose k : ℚ) * ∑ T ∈ Y.powersetCard k, f T * g T := by
  induction Y using Finset.induction_on_max generalizing k f g with
  | empty =>
    have : k = 0 := by simpa using hk
    simp [this]
  | insert a S ha ih =>
    have hna : a ∉ S := fun h => lt_irrefl _ (ha a h)
    by_cases heq : k = (insert a S).card
    · rw [heq, powersetCard_self, Nat.choose_self]
      simp
    cases k with
    | zero => simp
    | succ k =>
      rw [card_insert_of_notMem hna] at hk heq
      have hk' : k+1 ≤ S.card := by omega
      have ha' : 0 < (S.card.choose (k+1) : ℚ) := by exact_mod_cast Nat.choose_pos hk'
      have hb' : 0 < (S.card.choose k : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ S.card)
      rw [split_sum S a hna, split_sum S a hna, split_sum S a hna,
        card_insert_of_notMem hna, Nat.choose_succ_succ, Nat.cast_add, add_comm (S.card.choose k : ℚ)]
      exact mix ha' hb' (ih (k+1) hk' f g hf.small hg.small)
        (ih k (by omega) _ _ (hf.big hna) (hg.big hna))
        (adjoining_largest S a ha k f hf) (adjoining_largest S a ha k g hg)

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*}

theorem mean_nonneg {Y : Finset α} {k : ℕ} {f : Finset α → ℚ}
    (hf : ∀ T ∈ Y.powersetCard k, 0 ≤ f T) : 0 ≤ expect Y k f := by
  exact div_nonneg (sum_nonneg hf) (by positivity)

theorem mean_mono {Y : Finset α} {k : ℕ} {f g : Finset α → ℚ}
    (h : ∀ T ∈ Y.powersetCard k, f T ≤ g T) : expect Y k f ≤ expect Y k g := by
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma mean_add (Y : Finset α) (k : ℕ) (f g : Finset α → ℚ) :
    expect Y k (fun T => f T + g T) = expect Y k f + expect Y k g := by
  unfold expect
  rw [sum_add_distrib, add_div]

lemma mean_sub (Y : Finset α) (k : ℕ) (f g : Finset α → ℚ) :
    expect Y k (fun T => f T - g T) = expect Y k f - expect Y k g := by
  unfold expect
  rw [sum_sub_distrib, sub_div]

lemma mean_mul (Y : Finset α) (k : ℕ) (c : ℚ) (f : Finset α → ℚ) :
    expect Y k (fun T => c * f T) = c * expect Y k f := by
  unfold expect
  rw [← mul_sum, mul_div_assoc]

lemma mean_const (Y : Finset α) (k : ℕ) (hy : k ≤ Y.card) (c : ℚ) :
    expect Y k (fun _ => c) = c := by
  have hp : (Y.card.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hy).ne'
  unfold expect
  rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_comm, mul_div_cancel_right₀ _ hp]

lemma mean_eq {Y : Finset α} {k : ℕ} {f g : Finset α → ℚ}
    (h : ∀ T ∈ Y.powersetCard k, f T = g T) : expect Y k f = expect Y k g := by
  unfold expect
  rw [sum_congr rfl h]

lemma mean_sq_nonneg (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) :
    0 ≤ expect Y k (fun T => f T ^ 2) :=
  mean_nonneg fun _ _ => sq_nonneg _

lemma level1_cost (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    q1 Y.card k * (∑ i ∈ Y, (a i)^2) ≤
      2 * expect Y k (fun T => (∑ i ∈ T, a i)^2) := by
  classical
  have h := level1_second_moment_ge Y k hk hy a hsum
  have h' : 0 ≤ q1 Y.card k * (∑ i ∈ Y, (a i)^2) :=
    mul_nonneg (q1_nonneg _ _) (sum_nonneg fun i _ => sq_nonneg _)
  linarith only [h, mul_nonneg h' (show 0 ≤ 1 - 2*q1 Y.card k by
    linarith only [q1_le_one_third Y.card k hy])]

private lemma bound_fourth (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) {t : ℚ}
    (hb : ∀ i ∈ Y, (a i)^2 ≤ 16 * t^2)
    (hv : expect Y k (fun T => (∑ i ∈ T, a i)^2) ≤ t^2) :
    expect Y k (fun T => (∑ i ∈ T, a i)^4) ≤
      44 * t^2 * expect Y k (fun T => (∑ i ∈ T, a i)^2) := by
  classical
  have hc := level1_cost Y k hk hy a hsum
  rw [level1_fourth_moment Y k hk (by omega) a hsum]
  set v := expect Y k (fun T => (∑ i ∈ T, a i)^2)
  set p := q1 Y.card k
  set u := q2 Y.card k
  set w := q3 Y.card k
  set z := q4 Y.card k
  set b := ∑ i ∈ Y, (a i)^2
  set c := ∑ i ∈ Y, (a i)^4
  have hp : 0 ≤ p := q1_nonneg _ _
  have hu : 0 ≤ u := q2_nonneg _ _
  have hw : 0 ≤ w := q3_nonneg _ _
  have hz : 0 ≤ z := q4_nonneg _ _
  have hp3 : p ≤ 1/3 := q1_le_one_third _ _ hy
  have hu' : u ≤ p*p := q2_le_mul_q1 _ _ hk hy
  have hw' : w ≤ p*u := q3_le_mul_q2 _ _ hk hy
  have hz' : z ≤ p*w := q4_le_mul_q3 _ _ hk hy
  have h1 : p - 7*u + 12*w - 6*z ≤ p := by nlinarith
  have h2 : u - 2*w + z ≤ p^2 := by nlinarith
  have hb0 : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ => by positivity
  have hc' : c ≤ 16*t^2*b := by
    unfold b c
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    nlinarith only [mul_le_mul_of_nonneg_right (hb i hi) (sq_nonneg (a i))]
  have hv0 : 0 ≤ v := mean_sq_nonneg _ _ _
  have h3 : p*c ≤ 32*t^2*v := by
    linarith only [mul_le_mul_of_nonneg_left hc' hp,
      mul_le_mul_of_nonneg_left hc (sq_nonneg t)]
  have h4 : p^2*b^2 ≤ 4*t^2*v := by
    linarith only [mul_le_mul hc hc (mul_nonneg hp hb0) (by positivity),
      mul_le_mul_of_nonneg_left hv hv0]
  linarith only [h3, h4, mul_le_mul_of_nonneg_right h1 hc0,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg b)]

private lemma reverse_l1 (Y : Finset α) (k : ℕ) (L : Finset α → ℚ) {t : ℚ} (ht : 0 ≤ t)
    (h4 : expect Y k (fun T => L T ^ 4) ≤
      44 * t^2 * expect Y k (fun T => L T ^ 2)) :
    expect Y k (fun T => L T ^ 2) ≤ 7 * t * expect Y k (fun T => |L T|) := by
  have h1 := expect_weighted_cs Y k (fun T => |L T|) (fun T => |L T|)
    (fun _ _ => abs_nonneg _)
  simp only [← sq, sq_abs] at h1
  have h2 := expect_cs Y k (fun T => |L T|) (fun T => L T ^ 2)
  simp only [sq_abs, ← pow_mul] at h2
  set v := expect Y k (fun T => L T ^ 2)
  set u := expect Y k (fun T => |L T|)
  set c := expect Y k (fun T => |L T| * L T ^ 2)
  have hv : 0 ≤ v := mean_sq_nonneg Y k L
  have hu : 0 ≤ u := mean_nonneg fun _ _ => abs_nonneg _
  have hc : c ≤ 7*t*v := by
    by_contra! h
    have hsq := mul_self_lt_mul_self (by positivity) h
    linarith only [hsq,h2,mul_le_mul_of_nonneg_left h4 hv,
      mul_nonneg (sq_nonneg t) (sq_nonneg v)]
  rcases hv.eq_or_lt with h|h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  linarith only [h1, mul_le_mul_of_nonneg_left hc hu]

/-- A variance bound linear in the average absolute deviation. -/
theorem variance_le_abs (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3*k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) {t : ℚ} (ht : 0 ≤ t)
    (hb : ∀ i ∈ Y, (a i)^2 ≤ 16*t^2)
    (hv : expect Y k (fun T => (∑ i ∈ T, a i)^2) ≤ t^2) :
    expect Y k (fun T => (∑ i ∈ T, a i)^2) ≤
      7*t * expect Y k (fun T => |∑ i ∈ T, a i|) :=
  reverse_l1 Y k _ ht (bound_fourth Y k hk hy a hsum hb hv)

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [LinearOrder α]

private lemma degree_diff_swap (Y : Finset α) (k : ℕ) (f : Finset α → ℚ)
    {i j : α} (hi : i ∈ Y) (hj : j ∈ Y) (hij : i ≠ j) :
    (∑ T ∈ Y.powersetCard k with i ∈ T, f T) =
      (∑ T ∈ Y.powersetCard k with j ∈ T, if i ∈ T then f T else f (insert i (T.erase j))) := by
  let swap (a b : α) (T : Finset α) := if b ∈ T then T else insert b (T.erase a)
  have hswap : ∀ (a b : α), b ∈ Y → ∀ T ∈ (Y.powersetCard k).filter (a ∈ ·),
      swap a b T ∈ (Y.powersetCard k).filter (b ∈ ·) := by
    intro a b hb T hT
    obtain ⟨hT',ha⟩ := mem_filter.mp hT
    obtain ⟨ht,hk⟩ := mem_powersetCard.mp hT'
    unfold swap
    by_cases hbT : b ∈ T
    · rw [if_pos hbT]
      exact mem_filter.mpr ⟨hT',hbT⟩
    rw [if_neg hbT]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hb ((erase_subset _ _).trans ht),?_⟩,
      mem_insert_self _ _⟩
    rw [card_insert_of_notMem (fun h => hbT (mem_of_mem_erase h)),card_erase_of_mem ha]
    have := card_pos.mpr (show T.Nonempty from ⟨a,ha⟩)
    omega
  have inv : ∀ (a b : α), a ≠ b → ∀ T ∈ (Y.powersetCard k).filter (a ∈ ·),
      swap b a (swap a b T) = T := by
    intro a b hab T hT
    have ha := (mem_filter.mp hT).2
    by_cases hb : b ∈ T
    · simp only [swap, if_pos ha, if_pos hb]
    have hb' : b ∉ T.erase a := fun h => hb (mem_of_mem_erase h)
    have ha' : a ∉ insert b (T.erase a) := by simp [hab]
    simp only [swap, if_neg hb, if_neg ha', erase_insert hb', insert_erase ha]
  symm
  exact sum_bij' (fun T _ => swap j i T) (fun T _ => swap i j T)
    (hswap j i hi) (hswap i j hj) (inv j i hij.symm) (inv i j hij) (fun T _ => by
      dsimp [swap]
      split <;> rfl)

lemma coeff_compare {Y : Finset α} {k : ℕ} {f : Finset α → ℚ}
    {i j : α} (hi : i ∈ Y) (hj : j ∈ Y)
    (hf : ∀ T ⊆ Y, T.card + 1 = k → i ∉ T → j ∉ T → f (insert i T) ≤ f (insert j T)) :
    level1Coeff Y k f i ≤ level1Coeff Y k f j := by
  by_cases hij : i = j
  · rw [hij]
  unfold level1Coeff
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by positivity)
  rw [← sum_filter, ← sum_filter, degree_diff_swap Y k f hi hj hij]
  apply sum_le_sum
  intro T hT
  obtain ⟨ht,hjT⟩ := mem_filter.mp hT
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  split
  · exact le_rfl
  rename_i hiT
  have hp := card_pos.mpr (show T.Nonempty from ⟨j,hjT⟩)
  have h := hf (T.erase j) ((erase_subset _ _).trans hs) (by rw [card_erase_of_mem hjT]; omega)
    (fun h => hiT (mem_of_mem_erase h)) (notMem_erase _ _)
  rwa [insert_erase hjT] at h

lemma MovesRight.coeff {Y : Finset α} {k : ℕ} {f : Finset α → ℚ} (hf : MovesRight Y k f)
    {i j : α} (hi : i ∈ Y) (hj : j ∈ Y) (hij : i < j) :
    level1Coeff Y k f i ≤ level1Coeff Y k f j :=
  coeff_compare hi hj (fun T hT ht => hf T hT ht i hi j hj hij)

lemma MovesRight.projection {Y : Finset α} {k : ℕ} {f : Finset α → ℚ}
    (hf : MovesRight Y k f) : MovesRight Y k (proj1 Y k f) := by
  intro T _ _ i hi j hj hij hiT hjT
  unfold proj1
  rw [sum_insert hiT, sum_insert hjT]
  exact add_le_add (hf.coeff hi hj hij) le_rfl

lemma associated (Y : Finset α) (k : ℕ) (hy : k ≤ Y.card)
    (f g : Finset α → ℚ) (hf : MovesRight Y k f) (hg : MovesRight Y k g) :
    expect Y k f * expect Y k g ≤ expect Y k (fun T => f T * g T) := by
  have h := layer_association Y k hy f g hf hg
  have hp : 0 < (Y.card.choose k : ℚ) := by exact_mod_cast Nat.choose_pos hy
  unfold expect
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hp hp) hp]
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

/-- The positive projection mass on a shifted set costs at most the variance
plus its share under independence. -/
theorem positive_projection (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k+1 ≤ Y.card)
    (f : Finset α → ℚ) (hf : MovesRight Y k f) :
    expect Y k (fun T => f T * max (proj1 Y k f T) 0) ≤
      expect Y k (fun T => (proj1 Y k f T)^2) +
      expect Y k f * expect Y k (fun T => max (proj1 Y k f T) 0) := by
  let L := proj1 Y k f
  have hmono : MovesRight Y k (fun T => L T - max (L T) 0) := by
    intro T hT ht i hi j hj hij hiT hjT
    have h : L (insert i T) ≤ L (insert j T) := hf.projection T hT ht i hi j hj hij hiT hjT
    dsimp only
    simp only [max_def]
    split_ifs <;> linarith
  have h := associated Y k (by omega) f _ hf hmono
  simp only [mul_sub, mean_sub] at h
  unfold L at h
  rw [expect_proj1_eq_zero Y k hk hy f,expect_mul_proj1 Y k hk hy f] at h
  linarith only [h]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]

def ratio (n k : ℕ) : ℚ := (k : ℚ) / ((n-k : ℕ) : ℚ)

lemma op_eq_complement {Y E : Finset α} {k : ℕ} (hE : E ∈ Y.powersetCard k)
    (f : Finset α → ℚ) : bipartiteOp Y k k f E = expect (Y \ E) k f := by
  have heq : (Y.powersetCard k).filter (Disjoint E) = (Y \ E).powersetCard k := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]
    tauto
  unfold bipartiteOp expect
  rw [← sum_filter, heq, card_sdiff_of_subset (mem_powersetCard.mp hE).1,
    (mem_powersetCard.mp hE).2]

lemma avg_linear (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card) (a : α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, a i) = ((k : ℚ) / Y.card) * ∑ i ∈ Y, a i := by
  unfold expect
  have e : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, a i) =
      (∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, if i ∈ T then a i else 0) := by
    refine sum_congr rfl ?_
    intro T hT
    have : Y.filter (· ∈ T) = T := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_powersetCard.mp hT).1 h,h⟩⟩
    rw [← sum_filter, this]
  rw [e, sum_comm, sum_div, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_mem_powersetCard Y k i hi hk,
    mul_div_right_comm, choose_pred_eq_mul_div _ _ hk hy]

lemma op_linear (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 2*k ≤ Y.card)
    (f : Finset α → ℚ) (E : Finset α) (hE : E ∈ Y.powersetCard k) :
    bipartiteOp Y k k (proj1 Y k f) E = -(ratio Y.card k * proj1 Y k f E) := by
  rw [op_eq_complement hE]
  obtain ⟨hEY,hEk⟩ := mem_powersetCard.mp hE
  have hcard : (Y \ E).card = Y.card - k := by rw [card_sdiff_of_subset hEY, hEk]
  have hsum := sum_sdiff hEY (f := level1Coeff Y k f)
  rw [sum_level1Coeff_eq_zero Y k hk (by omega) f] at hsum
  unfold proj1 ratio
  rw [avg_linear (Y \ E) k hk (by omega), hcard, eq_neg_of_add_eq_zero_left hsum, mul_neg]

lemma op_selfAdjoint (Y : Finset α) (k : ℕ) (f g : Finset α → ℚ) :
    expect Y k (fun T => f T * bipartiteOp Y k k g T) =
    expect Y k (fun T => g T * bipartiteOp Y k k f T) := by
  unfold expect bipartiteOp
  congr 1
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun E _ => ?_
  by_cases h : Disjoint E T
  · rw [if_pos h, if_pos h.symm, mul_comm]
  · rw [if_neg h, if_neg (fun h' : Disjoint T E => h h'.symm),mul_zero,mul_zero]

lemma mean_op (Y : Finset α) (k : ℕ) (hy : 2*k ≤ Y.card) (f : Finset α → ℚ) :
    expect Y k (bipartiteOp Y k k f) = expect Y k f := by
  have h := op_selfAdjoint Y k (fun _ => 1) f
  simp only [one_mul] at h
  rw [h]
  refine mean_eq fun E hE => ?_
  obtain ⟨hEY,hEk⟩ := mem_powersetCard.mp hE
  rw [op_eq_complement hE, mean_const (Y \ E) k
    (by rw [card_sdiff_of_subset hEY,hEk]; omega), mul_one]

lemma op_remainder (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 2*k ≤ Y.card)
    (f : Finset α → ℚ) (E : Finset α) (hE : E ∈ Y.powersetCard k) :
    bipartiteOp Y k k (projGe2 Y k f) E =
      bipartiteOp Y k k f E - expect Y k f + ratio Y.card k * proj1 Y k f E := by
  rw [← neg_neg (ratio Y.card k * proj1 Y k f E), ← op_linear Y k hk hy f E hE,
    ← sub_eq_add_neg]
  have hsub : k ≤ (Y \ E).card := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hE).1, (mem_powersetCard.mp hE).2]
    omega
  rw [op_eq_complement hE, op_eq_complement hE, op_eq_complement hE]
  unfold projGe2
  rw [mean_sub, mean_sub, mean_const _ _ hsub]

lemma ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k := by unfold ratio; positivity

lemma sigma2_bound (n k : ℕ) (hk : 1 ≤ k) (hy : 2*k+1 ≤ n) :
    sigma2Sq n k k ≤ ratio n k ^ 4 := by
  let d := n - k
  have hd : k < d := by unfold d; omega
  have h0 : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : (0 : ℚ) < ((d-1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d-1)
  have hs : ((k-1 : ℕ) : ℚ) / ((d-1 : ℕ) : ℚ) ≤ (k : ℚ) / (d : ℚ) := by
    rw [div_le_div_iff₀ h1 h0]
    have : (k-1)*d ≤ k*(d-1) := by
      rw [Nat.sub_mul k 1 d, Nat.mul_sub k d 1, one_mul, mul_one]
      omega
    exact_mod_cast this
  have e : sigma2Sq n k k =
      ((k : ℚ) / d)^2 * (((k-1 : ℕ) : ℚ) / ((d-1 : ℕ) : ℚ))^2 := by
    unfold sigma2Sq
    change (((k*(k-1)*k*(k-1) : ℕ) : ℚ) / ((d*(d-1)*d*(d-1) : ℕ) : ℚ)) = _
    simp only [Nat.cast_mul, div_pow, div_mul_div_comm]
    ring
  rw [e]
  change _ ≤ ((k : ℚ) / d)^4
  rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, sq (((k : ℚ) / d)^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (sq_nonneg _)

/-- Spectral estimate after subtracting both the mean and the linear part. -/
theorem remainder_sq (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 2*k+1 ≤ Y.card)
    (f : Finset α → ℚ) (hlo : ∀ T ∈ Y.powersetCard k, 0 ≤ f T)
    (hhi : ∀ T ∈ Y.powersetCard k, f T ≤ 1) :
    expect Y k (fun T => (bipartiteOp Y k k (projGe2 Y k f) T)^2) ≤
      ratio Y.card k ^ 4 * expect Y k f := by
  let g := projGe2 Y k f
  have hg : expect Y k g = 0 := by
    unfold expect g
    rw [sum_projGe2_eq_zero _ _ hk (by omega), zero_div]
  have hzero : expect Y k (fun T => (proj1 Y k g T)^2) = 0 := by
    have h : ∀ T ∈ Y.powersetCard k, proj1 Y k g T = 0 := by
      intro T hT
      apply sum_eq_zero
      intro i hi
      unfold g level1Coeff
      rw [sum_mem_projGe2_eq_zero Y k hk (by omega) f i ((mem_powersetCard.mp hT).1 hi),
        sum_projGe2_eq_zero Y k hk (by omega), mul_zero, sub_zero, zero_div]
    unfold expect
    rw [sum_eq_zero (fun T hT => by rw [h T hT]; norm_num), zero_div]
  have he := expect_sub_mean_sq_eq Y k hk (by omega) g
  have h := bipartite_spectral_bound Y k k hk le_rfl (by omega) g
  simp only [hg, sub_zero, hzero, mul_zero, zero_add] at he h
  rw [← he] at h
  exact h.trans (mul_le_mul (sigma2_bound _ _ hk hy)
    (expect_projGe2_sq_le_expect Y k hk (by omega) f hlo hhi)
    (mean_sq_nonneg Y k g) (by positivity))

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
private lemma indicator_sq {Y : Finset α} {k : ℕ} {f : Finset α → ℚ}
    (h : ∀ T ∈ Y.powersetCard k, f T = 0 ∨ f T = 1) :
    expect Y k (fun T => f T ^ 2) = expect Y k f := by
  apply mean_eq
  intro T hT
  rcases h T hT with he | he <;> rw [he] <;> norm_num

lemma variance_le_mean (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k+1 ≤ Y.card)
    (f : Finset α → ℚ) (hi : ∀ T ∈ Y.powersetCard k, f T = 0 ∨ f T = 1) :
    expect Y k (fun T => (proj1 Y k f T)^2) ≤ expect Y k f := by
  have h := expect_cs Y k f (proj1 Y k f)
  rw [expect_mul_proj1 Y k hk hy f, indicator_sq hi] at h
  have hn := mean_sq_nonneg Y k (proj1 Y k f)
  have hy0 : 0 ≤ expect Y k f := (indicator_sq hi) ▸ mean_sq_nonneg Y k f
  nlinarith only [hn,hy0,h]

omit [LinearOrder α] in
private lemma mean_abs_bound (Y : Finset α) (k : ℕ) (hy : k ≤ Y.card)
    (g : Finset α → ℚ) {c : ℚ} (hc : 0 ≤ c)
    (hg : expect Y k (fun T => g T^2) ≤ c^2) :
    expect Y k (fun T => |g T|) ≤ c := by
  have h := expect_cs Y k (fun T => |g T|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, mean_const Y k hy] at h
  nlinarith only [h,hg,hc]

omit [LinearOrder α] in
private lemma twice_positive (Y : Finset α) (k : ℕ) (L : Finset α → ℚ)
    (h : expect Y k L = 0) :
    expect Y k (fun T => |L T|) = 2 * expect Y k (fun T => max (L T) 0) := by
  have e : (fun T => |L T|) = fun T => 2 * max (L T) 0 - L T := by
    funext T
    rw [abs_eq_max_neg, max_def, max_def]
    split_ifs <;> linarith
  rw [e,mean_sub,mean_mul,h,sub_zero]

/-- If every present set raises the disjoint hole density by at least δ,
then there is a uniform upper bound on δ. -/
theorem density_gap (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3*k ≤ Y.card)
    (f : Finset α → ℚ) (hs : MovesRight Y k f)
    (hi : ∀ T ∈ Y.powersetCard k, f T = 0 ∨ f T = 1)
    {t δ : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000) (hδ : 0 ≤ δ)
    (hsparse : expect Y k f ≤ t^2)
    (hb : ∀ i ∈ Y, (level1Coeff Y k f i)^2 ≤ 16*t^2)
    (hinc : ∀ T ∈ Y.powersetCard k, f T = 0 →
      expect Y k f + δ ≤ bipartiteOp Y k k f T) :
    (1 - expect Y k f) * δ ≤ 17 * ratio Y.card k ^ 2 * t^2 := by
  have hy' : k+1 ≤ Y.card := by omega
  have hf : ∀ T ∈ Y.powersetCard k, 0 ≤ f T := by
    intro T hT
    rcases hi T hT with he|he <;> norm_num [he]
  have hf' : ∀ T ∈ Y.powersetCard k, f T ≤ 1 := by
    intro T hT
    rcases hi T hT with he|he <;> norm_num [he]
  let L := proj1 Y k f
  let R := bipartiteOp Y k k (projGe2 Y k f)
  let P := fun T => max (L T) 0
  let D := ratio Y.card k
  let v := expect Y k (fun T => (L T)^2)
  let u := expect Y k P
  let y := expect Y k f
  have hD : 0 < D := by
    unfold D ratio
    exact div_pos (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast (show 0 < Y.card-k by omega))
  have hu : 0 ≤ u := mean_nonneg fun _ _ => le_max_right _ _
  have hv : 0 ≤ v := mean_sq_nonneg _ _ _
  have hy0 : 0 ≤ y := mean_nonneg hf
  have hvs : v ≤ t^2 := (variance_le_mean Y k hk hy' f hi).trans hsparse
  have hL0 : expect Y k L = 0 := expect_proj1_eq_zero _ _ hk hy' _
  have hR0 : expect Y k R = 0 := by
    unfold R
    rw [mean_op Y k (by omega)]
    unfold expect
    rw [sum_projGe2_eq_zero Y k hk hy',zero_div]
  have hR : expect Y k (fun T => R T ^ 2) ≤ D^4 * t^2 :=
    (remainder_sq Y k hk (by omega) f hf hf').trans
      (mul_le_mul_of_nonneg_left hsparse (by positivity))
  have hrabs : expect Y k (fun T => |R T|) ≤ D^2*t := by
    apply mean_abs_bound Y k (by omega) R (by positivity)
    exact hR.trans (by apply le_of_eq; ring)
  have hrh : -(D^2*t^2) ≤ expect Y k (fun T => f T * R T) := by
    have hc := expect_cs Y k f R
    rw [indicator_sq hi] at hc
    have hbb := mul_le_mul hsparse hR (mean_sq_nonneg Y k R) (sq_nonneg t)
    nlinarith only [hc,hbb, mul_nonneg (sq_nonneg D) (sq_nonneg t)]
  have htest : ∀ T ∈ Y.powersetCard k, f T = 0 → δ + D * L T ≤ R T := by
    intro T hT h0
    unfold R L D
    rw [op_remainder Y k hk (by omega) f T hT]
    linarith only [hinc T hT h0]
  have hU : u ≤ D*t + v + y*u := by
    have hm : expect Y k (fun T => D * P T) ≤
        expect Y k (fun T => |R T| + D * (f T * P T)) := by
      apply mean_mono
      intro T hT
      rcases hi T hT with he|he
      · rw [he, zero_mul, mul_zero,add_zero]
        unfold P
        rcases max_choice (L T) 0 with e|e
        · rw [e]
          exact le_trans (by linarith only [htest T hT he, hδ] : D*L T ≤ R T) (le_abs_self _)
        · rw [e, mul_zero]
          exact abs_nonneg _
      · rw [he,one_mul]
        exact le_add_of_nonneg_left (abs_nonneg _)
    rw [mean_mul, mean_add,mean_mul] at hm
    have hp : expect Y k (fun T => f T * P T) ≤ v + y*u := positive_projection Y k hk hy' f hs
    apply le_of_mul_le_mul_left _ hD
    unfold u at *
    linarith only [hm, hrabs, mul_le_mul_of_nonneg_left hp hD.le]
  have hV : v ≤ 16*D*t^2 := by
    have h : v ≤ 7*t*expect Y k (fun T => |L T|) :=
      variance_le_abs Y k hk hy (level1Coeff Y k f) (sum_level1Coeff_eq_zero Y k hk hy' f)
        ht hb hvs
    rw [twice_positive Y k L hL0] at h
    have h' : v ≤ 14*t*u := by unfold u P; linarith only [h]
    have hyv : y ≤ 1/1000 := hsparse.trans (by nlinarith only [ht,ht'])
    have hu' : u ≤ 8/7 * (D*t) := by
      linarith only [hU, h', mul_le_mul_of_nonneg_right ht' hu,
        mul_le_mul_of_nonneg_right hyv hu,hu]
    linarith only [h',mul_le_mul_of_nonneg_left hu' ht]
  have hall : expect Y k (fun _ => δ) - δ * y ≤
      (expect Y k R - expect Y k (fun T => f T * R T)) -
      D * (expect Y k L - expect Y k (fun T => f T * L T)) := by
    unfold y
    rw [← mean_mul, ← mean_sub, ← mean_sub, ← mean_sub, ← mean_mul, ← mean_sub]
    apply mean_mono
    intro T hT
    rcases hi T hT with he|he
    · rw [he, mul_zero, zero_mul, zero_mul]
      linarith only [htest T hT he]
    · rw [he, mul_one, one_mul, one_mul]
      ring_nf
      exact le_rfl
  rw [mean_const Y k (by omega),hR0,hL0] at hall
  have hEL : expect Y k (fun T => f T * L T) = v := expect_mul_proj1 Y k hk hy' f
  rw [hEL] at hall
  change (1-y) * δ ≤ 17*D^2*t^2
  linarith only [hall,hrh,mul_le_mul_of_nonneg_left hV hD.le]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [LinearOrder α]

private lemma choose_half (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ((n-1).choose (k-1) : ℚ) ≤ 2 * ((n-2).choose (k-1) : ℚ) := by
  have h := Nat.choose_mul_succ_eq (n-2) (k-1)
  rw [show n-2+1=n-1 by omega, show n-1-(k-1)=n-k by omega] at h
  have h' : (n-1).choose (k-1)*(n-k) ≤ 2*(n-2).choose (k-1)*(n-k) := by
    rw [← h, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc := Nat.le_of_mul_le_mul_right h' (by omega : 0 < n-k)
  exact_mod_cast hc

lemma coeff_lower (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 2*k ≤ Y.card)
    (f : Finset α → ℚ) (hf : ∀ T ∈ Y.powersetCard k, 0 ≤ f T) (i : α) :
    -(2 * expect Y k f) ≤ level1Coeff Y k f i := by
  have hden : 0 < ((Y.card-2).choose (k-1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k-1 ≤ Y.card-2)
  have hsum : 0 ≤ ∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0 :=
    sum_nonneg fun T hT => ite_nonneg (hf T hT) le_rfl
  have he : (k : ℚ) / Y.card * (∑ T ∈ Y.powersetCard k, f T) =
      ((Y.card-1).choose (k-1) : ℚ) * expect Y k f := by
    rw [← choose_pred_eq_mul_div _ _ hk (by omega : k ≤ Y.card)]
    unfold expect
    ring
  unfold level1Coeff
  rw [le_div_iff₀ hden, he]
  linarith only [hsum, mul_le_mul_of_nonneg_right (choose_half _ _ hk hy) (mean_nonneg hf)]

/-- A family with a common tail of maximal degree has all coefficients
bounded by four times the square root of the hole density. -/
theorem repeated_max_bound (Y Z : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3*k ≤ Y.card)
    (hz : Z ⊆ Y) (hz' : Y.card ≤ 5*k*Z.card)
    (f : Finset α → ℚ) (hi : ∀ T ∈ Y.powersetCard k, f T = 0 ∨ f T = 1)
    (hm : ∀ i ∈ Y, ∀ j ∈ Z, level1Coeff Y k f i ≤ level1Coeff Y k f j)
    {t : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : expect Y k f ≤ t^2) :
    ∀ i ∈ Y, (level1Coeff Y k f i)^2 ≤ 16*t^2 := by
  let b := level1Coeff Y k f
  have hb := sum_level1Coeff_eq_zero Y k hk (by omega) f
  have hv := (variance_le_mean Y k hk (by omega) f hi).trans h
  have hq : q1 Y.card k * (∑ j ∈ Y, (b j)^2) ≤ 2*t^2 :=
    (level1_cost Y k hk hy b hb).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hy0 : (0 : ℚ) < Y.card := by exact_mod_cast (show 0 < Y.card by omega)
  have hc : 1 ≤ 5 * q1 Y.card k * (Z.card : ℚ) := by
    have h' : (Y.card : ℚ) ≤ 5 * k * (Z.card : ℚ) := by exact_mod_cast hz'
    unfold q1
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hy0, one_mul]
    exact h'
  intro i hiY
  change (b i)^2 ≤ 16*t^2
  by_cases hp : 0 ≤ b i
  · have hl : (Z.card : ℚ) * (b i)^2 ≤ ∑ j ∈ Y, (b j)^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact le_trans (sum_le_sum fun j hj => pow_le_pow_left₀ hp (hm i hiY j hj) 2)
        (sum_le_sum_of_subset_of_nonneg hz (fun j _ _ => sq_nonneg (b j)))
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (b i)),
      mul_le_mul_of_nonneg_left hl (q1_nonneg Y.card k), hq, sq_nonneg t]
  have hh : ∀ T ∈ Y.powersetCard k, 0 ≤ f T := by
    intro T hT
    rcases hi T hT with e|e <;> norm_num [e]
  have hm' : -(2*expect Y k f) ≤ b i := coeff_lower Y k hk (by omega) f hh i
  have hl : -2*t ≤ b i := by nlinarith only [hm',h,ht,ht']
  nlinarith only [hl,hp,sq_nonneg t]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset OMA.R_Erdos1020_erdos_1020_R2

variable {α : Type*} [DecidableEq α]

/-- Extend disjoint edges by a single nonempty edge. -/
lemma extend_edges {F M : Finset (Finset α)} {A : Finset α} {s : ℕ}
    (hA : A ∈ F) (hne : A.Nonempty) (hM : M ⊆ F) (hc : M.card = s)
    (hpair : (M : Set (Finset α)).Pairwise Disjoint)
    (hd : ∀ B ∈ M, Disjoint A B) : F.HasHypergraphMatching (s+1) := by
  have ha : A ∉ M := fun h => hne.ne_empty ((disjoint_self_iff_empty A).mp (hd A h))
  refine ⟨insert A M, insert_subset hA hM, by rw [card_insert_of_notMem ha,hc], ?_⟩
  rw [coe_insert, Set.pairwise_insert_of_symm]
  exact ⟨hpair,fun B hB _ => hd B hB⟩

/-- Removing one chosen edge reduces the forbidden matching size by one. -/
theorem complement_free {F : Finset (Finset α)} {A : Finset α} {s : ℕ}
    (hf : ¬ F.HasHypergraphMatching (s+1)) (hA : A ∈ F) (hne : A.Nonempty)
    (Y : Finset α) (k : ℕ) :
    ¬ (((Y \ A).powersetCard k).filter (· ∈ F)).HasHypergraphMatching s := by
  rintro ⟨M,hM,hc,hpair⟩
  apply hf
  apply extend_edges hA hne (M := M) (fun B hB => (mem_filter.mp (hM hB)).2) hc hpair
  intro B hB
  have hs := (mem_powersetCard.mp (mem_filter.mp (hM hB)).1).1
  exact (subset_sdiff.mp hs).2.symm

lemma fin_copy (Y : Finset α) (F : Finset (Finset α)) (r k : ℕ)
    (h : ¬ ((Y.powersetCard r).filter (· ∈ F)).HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin Y.card)), (∀ A ∈ G, A.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ G.card = ((Y.powersetCard r).filter (· ∈ F)).card := by
  classical
  let e : Fin Y.card ↪ α := Y.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Y))
  have he : univ.map e = Y := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact (Y.equivFin.symm j).property
    · intro hi
      refine ⟨Y.equivFin ⟨i,hi⟩, mem_univ _, ?_⟩
      change (Y.equivFin.symm (Y.equivFin ⟨i,hi⟩)).val = i
      rw [Equiv.symm_apply_apply]
  let G := ((univ : Finset (Fin Y.card)).powersetCard r).filter (fun T => T.map e ∈ F)
  have heq : (Y.powersetCard r).filter (· ∈ F) = G.map (mapEmbedding e).toEmbedding := by
    conv => lhs; arg 2; rw [← he]
    rw [powersetCard_map, filter_map]
    rfl
  refine ⟨G, fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2, ?_, ?_⟩
  · rintro ⟨M,hM,hc,hpair⟩
    apply h
    rw [heq]
    refine ⟨M.map (mapEmbedding e).toEmbedding, map_subset_map.mpr hM,
      by rw [card_map,hc], ?_⟩
    intro A hA B hB hab
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_map.mp hB
    exact (disjoint_map e).mpr (hpair hU hV (fun eq => hab (by rw [eq])))
  · rw [heq,card_map]

variable {n r s : ℕ}

/-- Maximum size, plus the usual shifting property. -/
structure Saturated (n r s : ℕ) (G : Finset (Finset (Fin n))) : Prop where
  uniform : ∀ E ∈ G, E.card = r
  free : ¬ G.HasHypergraphMatching (s+1)
  maximum : ∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
    ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card
  shift : ∀ T : Finset (Fin n), ∀ i j : Fin n, i < j → i ∉ T → j ∉ T →
    insert j T ∈ G → insert i T ∈ G

theorem exists_saturated (F : Finset (Finset (Fin n)))
    (hF : ∀ E ∈ F, E.card = r) (hf : ¬ F.HasHypergraphMatching (s+1)) :
    ∃ G, Saturated n r s G ∧ F.card ≤ G.card := by
  classical
  let C := (univ : Finset (Finset (Finset (Fin n)))).filter fun H =>
    (∀ E ∈ H, E.card = r) ∧ ¬ H.HasHypergraphMatching (s+1)
  have hFC : F ∈ C := mem_filter.mpr ⟨mem_univ _,hF,hf⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image C card ⟨F,hFC⟩
  obtain ⟨_,hu,hn⟩ := mem_filter.mp hH
  obtain ⟨G,hc,hg,hgf,hs⟩ := Shifting.exists_shifted r (s+1) H hu hn
  refine ⟨G, ⟨hg,hgf,?_,?_⟩,hc.symm ▸ hmax F hFC⟩
  · intro K hk hnk
    rw [hc]
    exact hmax K (mem_filter.mpr ⟨mem_univ _,hk,hnk⟩)
  · intro T i j hij hi hj h
    have hh := Shifting.shifted_mem G hs (insert j T) h i j hij
      (by simp [hij.ne,hi]) (mem_insert_self _ _)
    have eq : (insert j T ∪ {i}) \ {j} = insert i T := by
      ext x
      by_cases he : x = j
      · subst x
        simp [hij.ne',hj]
      · simp [he]
    rwa [eq] at hh

variable {G : Finset (Finset (Fin n))}

lemma Saturated.blocker (h : Saturated n r s G) (A : Finset (Fin n)) (ha : A.card = r)
    (hA : A ∉ G) :
    ∃ M ⊆ G, M.card = s ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
      ∀ E ∈ M, Disjoint A E := by
  have hm : (insert A G).HasHypergraphMatching (s+1) := by
    by_contra hf
    have hh := h.maximum (insert A G) (by
      intro E hE
      rcases mem_insert.mp hE with rfl|hE
      · exact ha
      · exact h.uniform _ hE) hf
    rw [card_insert_of_notMem hA] at hh
    omega
  obtain ⟨M,hM,hc,hd⟩ := hm
  have hAM : A ∈ M := by
    by_contra hn
    apply h.free
    refine ⟨M, ?_,hc,hd⟩
    intro E he
    exact (mem_insert.mp (hM he)).resolve_left fun eq => hn (eq ▸ he)
  refine ⟨M.erase A, ?_, by rw [card_erase_of_mem hAM,hc]; omega, ?_, ?_⟩
  · intro E hE
    exact (mem_insert.mp (hM (mem_of_mem_erase hE))).resolve_left (mem_erase.mp hE).1
  · intro E he B hb
    exact hd (mem_of_mem_erase he) (mem_of_mem_erase hb)
  · intro E he
    exact hd hAM (mem_of_mem_erase he) (mem_erase.mp he).1.symm

/-- Edges containing a tail label can use any other label instead. -/
theorem Saturated.exchange (h : Saturated n r s G) (hr : 1 ≤ r)
    (T : Finset (Fin n)) (ht : T.card + 1 = r) (i j : Fin n) (hi : i ∉ T) (hj : j ∉ T)
    (hlate : r*(s+1)-1 ≤ j.val) (hT : insert j T ∈ G) : insert i T ∈ G := by
  by_contra hn
  obtain ⟨M,hM,hc,hpair,hd⟩ := h.blocker (insert i T) (by rw [card_insert_of_notMem hi,ht]) hn
  let U := M.biUnion id ∪ T
  have hu : U.card ≤ s*r + T.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    calc
      (M.biUnion id).card ≤ ∑ E ∈ M, E.card := card_biUnion_le
      _ = ∑ _ ∈ M, r := sum_congr rfl fun E he => h.uniform E (hM he)
      _ = s*r := by rw [sum_const,hc,smul_eq_mul]
  have hroom : U.card < ((univ : Finset (Fin n)).filter (fun x => x.val < j.val+1)).card := by
    rw [Shifting.card_lt _ (by omega)]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm r s] at hlate
    omega
  obtain ⟨x,hx,hxU⟩ := exists_mem_notMem_of_card_lt_card hroom
  have hxT : x ∉ T := fun hh => hxU (mem_union_right _ hh)
  have he : insert x T ∈ G := by
    have hle : x ≤ j := Nat.le_of_lt_succ (mem_filter.mp hx).2
    rcases hle.eq_or_lt with h'|h'
    · rwa [h']
    exact h.shift T x j h' hxT hj hT
  apply h.free
  apply extend_edges he (by exact ⟨x,mem_insert_self _ _⟩) hM hc hpair
  intro E hE
  rw [disjoint_insert_left]
  refine ⟨fun hxe => hxU (mem_union_left _ (mem_biUnion.mpr ⟨E,hE,hxe⟩)), ?_⟩
  exact (hd E hE).mono_left (subset_insert _ _)

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean
open OMA.R_Erdos1020_erdos_1020_R2

variable {α : Type*} [DecidableEq α]

def holes (G : Finset (Finset α)) (T : Finset α) : ℚ :=
  if T ∈ G then 0 else 1

lemma holes_values (G : Finset (Finset α)) (T : Finset α) :
    holes G T = 0 ∨ holes G T = 1 := by
  unfold holes
  split <;> simp

lemma holes_mono (G : Finset (Finset α)) {T U : Finset α}
    (h : U ∈ G → T ∈ G) : holes G T ≤ holes G U := by
  unfold holes
  split_ifs with ht hu hu
  · exact le_rfl
  · exact zero_le_one
  · exact (ht (h hu)).elim
  · exact le_rfl

lemma hole_density (Y : Finset α) (r : ℕ) (hr : r ≤ Y.card) (F : Finset (Finset α)) :
    expect Y r (holes F) = 1 -
      (((Y.powersetCard r).filter (· ∈ F)).card : ℚ) / (Y.card.choose r : ℚ) := by
  have eq : holes F = fun T => 1 - if T ∈ F then (1 : ℚ) else 0 := by
    funext T
    unfold holes
    split <;> norm_num
  rw [eq,mean_sub,mean_const Y r hr]
  unfold expect
  rw [sum_boole]

variable {n r s : ℕ} {G : Finset (Finset (Fin n))}

lemma full_hole_density (hr : r ≤ n) (hg : ∀ E ∈ G, E.card = r) :
    expect univ r (holes G) = 1 - (G.card : ℚ) / (n.choose r : ℚ) := by
  have e : ((univ : Finset (Fin n)).powersetCard r).filter (· ∈ G) = G := by
    ext E
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
    exact ⟨fun h => h.2, fun h => ⟨hg _ h,h⟩⟩
  rw [hole_density _ r (by simpa using hr), e, card_univ, Fintype.card_fin]

lemma Saturated.ordered_holes (h : Saturated n r s G) :
    MovesRight univ r (holes G) := by
  intro T _ _ i _ j _ hij hi hj
  exact holes_mono G (h.shift T i j hij hi hj)

lemma Saturated.bound_coeff (h : Saturated n r s G) (hr : 1 ≤ r)
    (hn : 4*(r*(s+1))+s ≤ 4*n) (hn' : 3*r ≤ n)
    {t : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsp : expect univ r (holes G) ≤ t^2) :
    ∀ i ∈ (univ : Finset (Fin n)), (level1Coeff univ r (holes G) i)^2 ≤ 16*t^2 := by
  let Z := (univ : Finset (Fin n)).filter fun x => r*(s+1)-1 ≤ x.val ∧ x.val < n
  have hc : Z.card = n - (r*(s+1)-1) := Shifting.card_Ico _ _ (by omega) le_rfl
  have hpos : 1 ≤ r*(s+1) := Nat.mul_pos hr (Nat.succ_pos _)
  have hq : s+1 ≤ 4*Z.card := by omega
  have hq' : n ≤ 5*r*Z.card := by
    have h1 := Nat.mul_le_mul_left r hq
    have h2 := Nat.mul_le_mul_right Z.card hr
    nlinarith only [h1,h2,show n ≤ r*(s+1)+Z.card by omega]
  apply repeated_max_bound univ Z r hr (by simpa using hn') (subset_univ _)
    (by simpa using hq') (holes G) (fun T _ => holes_values G T) _ ht ht' hsp
  intro i hi j hj
  apply coeff_compare hi (mem_univ j)
  intro T _ htT hiT hjT
  exact holes_mono G (h.exchange hr T htT i j hiT hjT (mem_filter.mp hj).2.1)

lemma Saturated.gap (h : Saturated n r s G) (hr : 1 ≤ r)
    (hn : 4*(r*(s+1))+s ≤ 4*n) (hn' : 3*r ≤ n)
    {t δ : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000) (hδ : 0 ≤ δ)
    (hsp : expect univ r (holes G) ≤ t^2)
    (hinc : ∀ E ∈ G, expect univ r (holes G) + δ ≤ expect (univ \ E) r (holes G)) :
    (1 - expect univ r (holes G)) * δ ≤ 17 * ratio n r ^ 2 * t^2 := by
  have hi : ∀ E ∈ (univ : Finset (Fin n)).powersetCard r, holes G E = 0 →
      expect univ r (holes G) + δ ≤ bipartiteOp univ r r (holes G) E := by
    intro E he he0
    rw [op_eq_complement he]
    apply hinc
    by_contra hh
    simp [holes, hh] at he0
  simpa only [card_univ,Fintype.card_fin] using
    density_gap univ r hr (by simpa using hn') (holes G) h.ordered_holes
      (fun T _ => holes_values G T) ht ht' hδ hsp
      (h.bound_coeff hr hn hn' ht (by linarith) hsp) hi

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean
open OMA.R_Erdos1020_erdos_1020_R2

def loss (s : ℕ) : ℚ := (1 + 200 / (s : ℚ)) / 100000000

def gain (s : ℕ) : ℚ := 1 / (500000 * (s : ℚ)^2)

lemma gain_pos (s : ℕ) (hs : 1 ≤ s) : 0 < gain s := by
  have h : (0:ℚ) < s := by exact_mod_cast (by omega : 0 < s)
  unfold gain
  positivity

private lemma loss_small (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 1000) :
    loss s ≤ 1 / ((s : ℚ)+1) := by
  have h : (1:ℚ) ≤ s := by exact_mod_cast hs
  have h' : (s : ℚ) ≤ 1000 := by exact_mod_cast hs'
  have h1 : (200:ℚ) / s ≤ 200 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h2 : (1:ℚ)/1001 ≤ 1 / ((s : ℚ)+1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  unfold loss
  linarith

private lemma loss_large (s : ℕ) (hs : 1000 < s) : loss s ≤ (1/5000)^2 := by
  have h : (1000:ℚ) < s := by exact_mod_cast hs
  have h1 : (200:ℚ) / s ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold loss
  linarith

private lemma loss_step (s : ℕ) (hs : 1000 < s) :
    loss s + gain s ≤ loss (s-1) := by
  have h : (1000:ℚ) < s := by exact_mod_cast hs
  have h0 : (0:ℚ) < s := by linarith
  have h1 : (0:ℚ) < (s:ℚ)-1 := by linarith
  unfold loss gain
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  field_simp
  linarith

private lemma ratio_upper (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r*(s+1) ≤ n) :
    ratio n r ≤ 1 / (s : ℚ) := by
  rw [Nat.mul_add, Nat.mul_one] at hn
  have hp : (0:ℚ) < s := by exact_mod_cast (by omega : 0 < s)
  have hrs : 1 ≤ r*s := Nat.mul_pos hr hs
  have hd : (0:ℚ) < ((n-r:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < n-r)
  unfold ratio
  rw [div_le_div_iff₀ hd hp, one_mul]
  exact_mod_cast (show r*s ≤ n-r by omega)

private lemma violates_gap (n r s : ℕ) (hr : 1 ≤ r) (hs : 1000 < s)
    (hn : r*(s+1) ≤ n) {y : ℚ} (hy : y ≤ (1/5000)^2) :
    17 * ratio n r ^ 2 * (1/5000)^2 < (1-y)*gain s := by
  have h := pow_le_pow_left₀ (ratio_nonneg n r) (ratio_upper n r s hr (by omega) hn) 2
  have h0 : (0:ℚ) < s := by exact_mod_cast (by omega : 0 < s)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 17)) (by positivity))
  unfold gain
  field_simp
  linarith

private lemma base_loss {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hs' : s ≤ 1000)
    (hn : r*(s+1) ≤ n) (G : Finset (Finset (Fin n)))
    (hg : ∀ E ∈ G, E.card = r) (hf : ¬ G.HasHypergraphMatching (s+1)) :
    loss s ≤ 1 - (G.card : ℚ) / n.choose r := by
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right r (by omega : 0 < s+1)).trans hn
  have hc : 0 < (n.choose r : ℚ) := by exact_mod_cast Nat.choose_pos hrn
  have hp := packing_density n r (s+1) hr (by omega) (by rwa [Nat.mul_comm]) G hg hf
  rw [Nat.add_sub_cancel] at hp
  have hp' : ((s : ℚ)+1)*G.card ≤ (s : ℚ)*n.choose r := by exact_mod_cast hp
  apply (loss_small s hs hs').trans
  field_simp
  linarith

/-- An explicit deficit for every forbidden matching size and rank. -/
theorem dense_loss (r : ℕ) (hr : 1 ≤ r) (s : ℕ) (hs : 1 ≤ s) (n : ℕ)
    (hn : 4*(r*(s+1)) + s ≤ 4*n) (F : Finset (Finset (Fin n)))
    (hu : ∀ E ∈ F, E.card = r) (hf : ¬ F.HasHypergraphMatching (s+1)) :
    loss s ≤ 1 - (F.card : ℚ) / n.choose r := by
  induction s using Nat.strong_induction_on generalizing n with
  | h s ih =>
    have hroom : r*(s+1) ≤ n := by omega
    have hrn := (Nat.le_mul_of_pos_right r (by omega : 0 < s+1)).trans hroom
    by_cases hsmall : s ≤ 1000
    · exact base_loss hr hs hsmall hroom F hu hf
    have hbig : 1000 < s := by omega
    have h3 : 3*r ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left r (by omega : 3 ≤ s+1)).trans hroom
    obtain ⟨G,hg,hc⟩ := exists_saturated F hu hf
    suffices h : loss s ≤ expect univ r (holes G) by
      rw [full_hole_density hrn hg.uniform] at h
      exact h.trans (sub_le_sub_left (div_le_div_of_nonneg_right
        (by exact_mod_cast hc : (F.card : ℚ) ≤ G.card) (by positivity)) _)
    by_contra! hbad
    have hsp : expect univ r (holes G) ≤ (1/5000)^2 :=
      hbad.le.trans (loss_large _ hbig)
    apply (not_lt_of_ge (hg.gap hr hn h3 (by norm_num : (0:ℚ) ≤ 1/5000) (by norm_num)
      (gain_pos s hs).le hsp ?_)) (violates_gap n r s hr hbig hroom hsp)
    intro E he
    have hEc := hg.uniform E he
    have hne : E.Nonempty := card_pos.mp (by omega)
    let Y := (univ : Finset (Fin n)) \ E
    have hY : Y.card = n-r := by
      unfold Y
      rw [card_sdiff_of_subset (subset_univ E),card_univ,Fintype.card_fin,hEc]
    have hfree := complement_free hg.free he hne univ r
    obtain ⟨H,huH,hfH,hcard⟩ := fin_copy Y G r s hfree
    have hs' : s-1+1 = s := by omega
    have hroom' : 4*(r*(s-1+1))+(s-1) ≤ 4*Y.card := by
      rw [hs',hY]
      rw [Nat.mul_add,Nat.mul_one] at hn
      omega
    have hi := ih (s-1) (by omega) (by omega) Y.card hroom' H huH (by rwa [hs'])
    rw [hcard] at hi
    change _ ≤ expect Y r (holes G)
    rw [hole_density Y r (by omega)]
    exact (add_le_add hbad.le le_rfl).trans ((loss_step s hbig).trans hi)

/-- Rank-independent dense matching theorem on an arbitrary finite host. -/
theorem dense_matching {α : Type*} [DecidableEq α] (Y : Finset α)
    (r : ℕ) (hr : 1 ≤ r) (s : ℕ) (hs : 1 ≤ s)
    (hn : 4*(r*(s+1)) + s ≤ 4*Y.card) (F : Finset (Finset α))
    (hd : 100000000 * (Y.card.choose r - ((Y.powersetCard r).filter (· ∈ F)).card)
      < Y.card.choose r) :
    ((Y.powersetCard r).filter (· ∈ F)).HasHypergraphMatching (s+1) := by
  by_contra hf
  obtain ⟨G,hu,hg,hc⟩ := fin_copy Y F r (s+1) hf
  have h := dense_loss r hr s hs Y.card hn G hu hg
  have hle : G.card ≤ Y.card.choose r := by
    rw [hc, ← card_powersetCard]
    exact card_filter_le _ _
  rw [← hc] at hd
  have hd' : (100000000 : ℚ) * ((Y.card.choose r : ℚ)-G.card) < Y.card.choose r := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast hd
  have hrn : r ≤ Y.card := (Nat.le_mul_of_pos_right r (by omega : 0 < s+1)).trans (by omega)
  have hc' : 0 < (Y.card.choose r : ℚ) := by exact_mod_cast Nat.choose_pos hrn
  have hlo : (1:ℚ)/100000000 ≤ loss s := by
    unfold loss
    linarith only [show 0 ≤ (200:ℚ)/s by positivity]
  have hbound := hlo.trans h
  field_simp at hbound
  linarith only [hbound,hd']

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

/-- Basic tolerance used in the proof. -/
def tol : ℚ := 1 / 1000000000000

lemma tol_pos : 0 < tol := by norm_num [tol]

variable {α : Type*} [DecidableEq α]

/-- Evaluation of an indicator on a uniform layer. -/
def ind (A : Finset (Finset α)) (E : Finset α) : ℚ := if E ∈ A then 1 else 0

def dens (U : Finset α) (k : ℕ) (A : Finset (Finset α)) := expect U k (ind A)

lemma ind_nonneg (A : Finset (Finset α)) (E : Finset α) : 0 ≤ ind A E := by
  unfold ind
  split <;> norm_num

lemma ind_le_one (A : Finset (Finset α)) (E : Finset α) : ind A E ≤ 1 := by
  unfold ind
  split <;> norm_num

lemma dens_nonneg (U : Finset α) (k : ℕ) (A : Finset (Finset α)) :
    0 ≤ dens U k A := mean_nonneg fun E _ => ind_nonneg A E

lemma dens_le_one (U : Finset α) (k : ℕ) (hk : k ≤ U.card) (A : Finset (Finset α)) :
    dens U k A ≤ 1 := by
  have h := mean_mono (Y := U) (k := k) (f := ind A) (g := fun _ => 1)
    (fun E _ => ind_le_one A E)
  rwa [mean_const _ _ hk] at h

lemma dens_card (U : Finset α) (k : ℕ) (A : Finset (Finset α)) :
    dens U k A = (((U.powersetCard k).filter (· ∈ A)).card : ℚ) / (U.card.choose k : ℚ) := by
  unfold dens expect ind
  rw [sum_boole]

lemma missing_dens (U : Finset α) (k : ℕ) (hk : k ≤ U.card) (A : Finset (Finset α)) :
    expect U k (holes A) = 1 - dens U k A := by
  rw [hole_density U k hk, dens_card]

lemma ind_sq (U : Finset α) (k : ℕ) (A : Finset (Finset α)) :
    expect U k (fun E => ind A E ^ 2) = dens U k A := by
  refine mean_eq fun E _ => ?_
  unfold ind
  split <;> norm_num

lemma pythagoras (U : Finset α) (k : ℕ) (hk : 1 ≤ k) (hU : k+1 ≤ U.card)
    (F : Finset (Finset α)) :
    expect U k (fun T => proj1 U k (ind F) T ^ 2) +
    expect U k (fun T => projGe2 U k (ind F) T ^ 2) =
    dens U k F - dens U k F ^ 2 := by
  rw [← expect_sub_mean_sq_eq U k hk hU]
  have e : ∀ T, (ind F T - expect U k (ind F)) ^ 2 =
      (ind F T)^2 - 2*dens U k F * ind F T + dens U k F ^ 2 := by
    intro T
    unfold dens
    ring
  simp_rw [e]
  rw [mean_add,mean_sub,mean_mul,ind_sq,mean_const U k (by omega)]
  unfold dens
  ring

private lemma fourth_plain (U : Finset α) (k : ℕ) (hk : 1 ≤ k) (hU : 3*k ≤ U.card)
    (b : α → ℚ) (hs : ∑ i ∈ U, b i = 0)
    (hb : ∀ i ∈ U, (b i)^2 ≤ (1-400*tol)^2) :
    expect U k (fun T => (∑ i ∈ T, b i)^4) ≤
      (1-400*tol)^2 * (q1 U.card k * (∑ i ∈ U, b i ^ 2)) +
      3 * (q1 U.card k * (∑ i ∈ U, b i ^ 2))^2 := by
  rw [level1_fourth_moment U k hk (by omega) b hs]
  set p := q1 U.card k
  set u := q2 U.card k
  set w := q3 U.card k
  set z := q4 U.card k
  set a := ∑ i ∈ U, (b i)^2
  set c := ∑ i ∈ U, (b i)^4
  have hp : 0 ≤ p := q1_nonneg _ _
  have hu : 0 ≤ u := q2_nonneg _ _
  have hw : 0 ≤ w := q3_nonneg _ _
  have hz : 0 ≤ z := q4_nonneg _ _
  have hp3 : p ≤ 1/3 := q1_le_one_third _ _ hU
  have hu' : u ≤ p*p := q2_le_mul_q1 _ _ hk hU
  have hw' : w ≤ p*u := q3_le_mul_q2 _ _ hk hU
  have hz' : z ≤ p*w := q4_le_mul_q3 _ _ hk hU
  have h1 : p - 7*u + 12*w - 6*z ≤ p := by nlinarith
  have h2 : u - 2*w + z ≤ p^2 := by nlinarith
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ => by positivity
  have hc' : c ≤ (1-400*tol)^2*a := by
    unfold a c
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    nlinarith only [mul_le_mul_of_nonneg_right (hb i hi) (sq_nonneg (b i))]
  linarith only [mul_le_mul_of_nonneg_left hc' hp, mul_le_mul_of_nonneg_right h1 hc0,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg a)]

private lemma small_fourth {v c m p : ℚ} (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hvs : v ≤ 10*tol) (hp : p ≤ tol) (hc' : (1-p)*c ≤ v)
    (hm : m ≤ (1-400*tol)^2*c + 3*c^2) : m ≤ (1-600*tol)*v := by
  unfold tol at *
  have h1 : c ≤ (1+2/1000000000000)*v := by
    linarith only [hc',mul_le_mul_of_nonneg_right hp hc,hv]
  have h2 := pow_le_pow_left₀ hc h1 2
  linarith only [hm,h2,h1,mul_le_mul_of_nonneg_left hvs hv,hv]

private lemma proj_holder (U : Finset α) (k : ℕ) (hk : 1 ≤ k) (hU : k+1 ≤ U.card)
    (F : Finset (Finset α)) :
    (expect U k (fun T => proj1 U k (ind F) T ^ 2))^4 ≤
      dens U k F ^ 3 * expect U k (fun T => proj1 U k (ind F) T ^ 4) := by
  let L := proj1 U k (ind F)
  have h1 := expect_weighted_cs U k (ind F) L (fun T _ => ind_nonneg _ _)
  rw [show expect U k (fun T => ind F T * L T) = expect U k (fun T => L T ^ 2)
    from expect_mul_proj1 _ _ hk hU _] at h1
  have h2 := expect_cs U k (ind F) (fun T => L T ^ 2)
  rw [ind_sq] at h2
  simp only [← pow_mul] at h2
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (dens U k F))
  unfold L at h3 h4
  unfold dens at h4
  unfold dens
  linarith only [h3,h4]

/-- Either the density already gives a strict saving, or we need a bound
on the coefficients only in the sparse regime. -/
theorem projection_gap (U : Finset α) (k : ℕ) (hk : 1 ≤ k) (hU : 3*k ≤ U.card)
    (F : Finset (Finset α)) (hp : q1 U.card k ≤ tol)
    (hcoef : dens U k F < 10*tol →
      ∀ i ∈ U, (level1Coeff U k (ind F) i)^2 ≤ (1-400*tol)^2) :
    expect U k (fun T => proj1 U k (ind F) T ^ 2) ≤ (1-10*tol)*dens U k F := by
  let v := expect U k (fun T => proj1 U k (ind F) T ^ 2)
  let d := dens U k F
  have hv : 0 ≤ v := mean_sq_nonneg _ _ _
  have hd : 0 ≤ d := dens_nonneg _ _ _
  have hvar : v ≤ d - d^2 := le_trans (le_add_of_nonneg_right
    (mean_sq_nonneg U k (projGe2 U k (ind F)))) (pythagoras U k hk (by omega) F).le
  change v ≤ (1-10*tol)*d
  by_cases hbig : 10*tol ≤ d
  · linarith only [hvar,mul_le_mul_of_nonneg_right hbig hd]
  let b := level1Coeff U k (ind F)
  have hs := sum_level1Coeff_eq_zero U k hk (by omega) (ind F)
  have h1 := level1_second_moment_ge U k hk hU b hs
  have h2 := fourth_plain U k hk hU b hs (hcoef (lt_of_not_ge hbig))
  let c := q1 U.card k * (∑ i ∈ U, (b i)^2)
  have hc : 0 ≤ c := mul_nonneg (q1_nonneg _ _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hlow : (1-q1 U.card k)*c ≤ v := by
    unfold c
    rw [← mul_assoc, mul_comm (1-q1 U.card k)]
    exact h1
  have hvs : v ≤ 10*tol := by linarith only [hvar,hbig,sq_nonneg d]
  have hfour : expect U k (fun T => proj1 U k (ind F) T ^ 4) ≤ (1-600*tol)*v :=
    small_fourth hv hc hvs hp hlow h2
  have hp4 : v^4 ≤ d^3 * ((1-600*tol)*v) :=
    (proj_holder U k hk (by omega) F).trans (mul_le_mul_of_nonneg_left hfour (by positivity))
  by_contra! hbad
  have hpos : 0 ≤ (1-10*tol)*d := mul_nonneg (by norm_num [tol]) hd
  have hvp := lt_of_le_of_lt hpos hbad
  have h3 := pow_lt_pow_left₀ hbad hpos (by decide : (3:ℕ) ≠ 0)
  have h4 := mul_lt_mul_of_pos_right h3 hvp
  unfold tol at hp4 h4
  linarith only [h4,hp4,mul_nonneg (pow_nonneg hd 3) hv]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]

def ShadowOn (U : Finset α) (r : ℕ) (F B : Finset (Finset α)) : Prop :=
  ∀ T ∈ U.powersetCard r, T ∈ F → ∀ i ∈ T, T.erase i ∈ B

lemma ShadowOn.restrict {U V : Finset α} {r : ℕ} {F B : Finset (Finset α)}
    (h : ShadowOn U r F B) (hs : V ⊆ U) : ShadowOn V r F B := by
  intro T ht
  obtain ⟨hT,hc⟩ := mem_powersetCard.mp ht
  exact h T (mem_powersetCard.mpr ⟨hT.trans hs,hc⟩)

lemma ShadowOn.link_le {U : Finset α} {r : ℕ} {F B : Finset (Finset α)}
    (h : ShadowOn U r F B) (i : α) :
    (∑ T ∈ U.powersetCard r, if i ∈ T then ind F T else 0) ≤
      (((U.powersetCard (r-1)).filter (· ∈ B)).card : ℚ) := by
  unfold ind
  rw [← sum_filter, sum_boole]
  norm_cast
  apply card_le_card_of_injOn (fun T => T.erase i)
  · intro T hT
    obtain ⟨ht,hf⟩ := mem_filter.mp hT
    obtain ⟨ht',hi⟩ := mem_filter.mp ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht'
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,?_⟩,h T ht' hf i hi⟩
    rw [card_erase_of_mem hi, hc]
  · intro T ht V hv heq
    have hiT := (mem_filter.mp (mem_filter.mp ht).1).2
    have hiV := (mem_filter.mp (mem_filter.mp hv).1).2
    change T.erase i = V.erase i at heq
    simpa only [insert_erase hiT,insert_erase hiV] using congrArg (insert i) heq

private lemma choose_down (n k : ℕ) (hn : 1 ≤ n) :
    ((n-1).choose k : ℚ) * n = (n.choose k : ℚ) * ((n-k : ℕ) : ℚ) := by
  have h := Nat.choose_mul_succ_eq (n-1) k
  rw [Nat.sub_add_cancel hn] at h
  exact_mod_cast h

private lemma two_down (n r : ℕ) (hr : 1 ≤ r) (hy : 3*r ≤ n) (hp : q1 n r ≤ tol) :
    (1-2*tol) * (n.choose (r-1) : ℚ) ≤ ((n-2).choose (r-1) : ℚ) := by
  have hn : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn' : (0:ℚ) < ((n-1:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < n-1)
  have hs : (r:ℚ) ≤ tol * n := (div_le_iff₀ hn).mp hp
  have h1 := choose_down n (r-1) (by omega)
  have h2 := choose_down (n-1) (r-1) (by omega)
  rw [show n-1-1=n-2 by omega] at h2
  have h3 : (1-tol)*(n:ℚ) ≤ ((n-(r-1):ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega : r-1 ≤ n),Nat.cast_sub hr,Nat.cast_one]
    linarith
  have h4 : (1-tol)*((n-1:ℕ):ℚ) ≤ ((n-1-(r-1):ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega : r-1 ≤ n-1),Nat.cast_sub hr,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
    linarith only [hs,show tol ≤ 1 by norm_num [tol]]
  have h5 : (1-tol)*(n.choose (r-1) : ℚ) ≤ ((n-1).choose (r-1) : ℚ) := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [h1,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℚ) (n.choose (r-1)))]
  have h6 : (1-tol)*((n-1).choose (r-1) : ℚ) ≤ ((n-2).choose (r-1) : ℚ) := by
    apply le_of_mul_le_mul_right _ hn'
    linarith only [h2,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℚ) ((n-1).choose (r-1)))]
  linarith only [h6,mul_le_mul_of_nonneg_left h5 (by norm_num [tol] : 0 ≤ 1-tol),
    mul_nonneg (sq_nonneg tol) (Nat.cast_nonneg (α := ℚ) (n.choose (r-1)))]

private lemma co_bound {v d bc denom total : ℚ}
    (hc : 0 < total) (hc' : 0 < denom)
    (hdeg : v ≤ bc) (hsub : 0 ≤ d) (hden : (1-2*tol)*total ≤ denom)
    (hb : bc / total ≤ 1-750*tol) :
    (v-d)/denom ≤ 1-400*tol := by
  have h1 := (div_le_iff₀ hc).mp hb
  have h2 := mul_le_mul_of_nonneg_left hden (by norm_num [tol] : 0 ≤ 1-400*tol)
  have h3 : (1-750*tol) ≤ (1-400*tol)*(1-2*tol) := by norm_num [tol]
  rw [div_le_iff₀ hc']
  linarith only [hdeg,hsub,h1,h2,mul_le_mul_of_nonneg_right h3 hc.le]

private lemma coeff_from_shadow (U : Finset α) (r : ℕ) (hr : 1 ≤ r) (hU : 3*r ≤ U.card)
    (F B : Finset (Finset α)) (hsh : ShadowOn U r F B)
    (hp : q1 U.card r ≤ tol) (hb : dens U (r-1) B ≤ 1-750*tol) (i : α) :
    level1Coeff U r (ind F) i ≤ 1-400*tol := by
  have hc : 0 < (U.card.choose (r-1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r-1 ≤ U.card)
  have hc' : 0 < ((U.card-2).choose (r-1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r-1 ≤ U.card-2)
  have h0 : 0 ≤ ((r:ℚ) / U.card) * (∑ T ∈ U.powersetCard r, ind F T) :=
    mul_nonneg (by positivity) (sum_nonneg fun T _ => ind_nonneg F T)
  rw [dens_card] at hb
  unfold level1Coeff
  exact co_bound hc hc' (hsh.link_le i) h0 (two_down U.card r hr hU hp) hb

private lemma coeff_floor_ind (U : Finset α) (r : ℕ) (hr : 1 ≤ r) (hU : 3*r ≤ U.card)
    (F : Finset (Finset α)) (hp : q1 U.card r ≤ tol) (i : α) :
    -(2*dens U r F) ≤ level1Coeff U r (ind F) i := by
  have hc : 0 < (U.card.choose r : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ U.card)
  have hc' : 0 < ((U.card-2).choose (r-1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r-1 ≤ U.card-2)
  have hmul : q1 U.card r * (U.card.choose r : ℚ) = ((U.card-1).choose (r-1) : ℚ) := by
    exact ((div_eq_iff hc.ne').mp (choose_pred_eq_mul_div U.card r hr (by omega))).symm
  have hle : ((U.card-1).choose (r-1) : ℚ) ≤ 2 * ((U.card-2).choose (r-1) : ℚ) := by
    have he := two_down U.card r hr hU hp
    have h1 : ((U.card-1).choose (r-1) : ℚ) ≤ (U.card.choose (r-1) : ℚ) := by
      exact_mod_cast Nat.choose_le_choose (r-1) (Nat.sub_le _ _)
    unfold tol at he
    linarith only [he,h1,Nat.cast_nonneg (α := ℚ) (U.card.choose (r-1))]
  have hh : 0 ≤ ∑ T ∈ U.powersetCard r, if i ∈ T then ind F T else 0 :=
    sum_nonneg fun T _ => ite_nonneg (ind_nonneg F T) le_rfl
  have eq : (r : ℚ) / U.card * (∑ T ∈ U.powersetCard r, ind F T) =
      ((U.card-1).choose (r-1) : ℚ) * dens U r F := by
    rw [← hmul]
    unfold dens expect q1
    rw [mul_assoc, mul_div_cancel₀ _ hc.ne']
  unfold level1Coeff
  rw [le_div_iff₀ hc',eq]
  linarith only [hh,mul_le_mul_of_nonneg_right hle (dens_nonneg U r F)]

theorem shadow_projection_gap (U : Finset α) (r : ℕ) (hr : 1 ≤ r) (hU : 3*r ≤ U.card)
    (F B : Finset (Finset α)) (hsh : ShadowOn U r F B)
    (hp : q1 U.card r ≤ tol) (hb : dens U (r-1) B ≤ 1-750*tol) :
    expect U r (fun T => proj1 U r (ind F) T ^ 2) ≤ (1-10*tol)*dens U r F := by
  refine projection_gap U r hr hU F hp ?_
  intro hd i _
  have h' : -(2*dens U r F) ≤ level1Coeff U r (ind F) i :=
    coeff_floor_ind U r hr hU F hp i
  have hl : -(1-400*tol) ≤ level1Coeff U r (ind F) i := by
    linarith only [h',hd,show 420*tol ≤ 1 by norm_num [tol]]
  exact sq_le_sq' hl (coeff_from_shadow U r hr hU F B hsh hp hb i)

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]

lemma op_on_smaller {U E : Finset α} {r : ℕ} (hE : E ∈ U.powersetCard r)
    (k : ℕ) (f : Finset α → ℚ) : bipartiteOp U k r f E = expect (U \ E) k f := by
  have heq : (U.powersetCard k).filter (Disjoint E) = (U \ E).powersetCard k := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]
    tauto
  unfold bipartiteOp expect
  rw [← sum_filter, heq, card_sdiff_of_subset (mem_powersetCard.mp hE).1,
    (mem_powersetCard.mp hE).2]

lemma sigma1_le (n k r : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r) (hy : 3*r ≤ n) :
    sigma1Sq n k r ≤ ratio n r ^ 2 := by
  have h1 : (0:ℚ) < ((n-r:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < n-r)
  have hx : (k : ℚ) / ((n-k:ℕ):ℚ) ≤ (r : ℚ) / ((n-r:ℕ):ℚ) :=
    div_le_div₀ (by positivity) (by exact_mod_cast hkr) h1
      (by exact_mod_cast (show n-r ≤ n-k by omega))
  have he : sigma1Sq n k r = ratio n r * ((k : ℚ) / ((n-k:ℕ):ℚ)) := by
    unfold sigma1Sq ratio
    rw [div_mul_div_comm, Nat.cast_mul, Nat.cast_mul]
  rw [he,sq]
  exact mul_le_mul_of_nonneg_left hx (ratio_nonneg _ _)

lemma sigma2_le_first (n k r : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r) (hy : 3*r ≤ n) :
    sigma2Sq n k r ≤ sigma1Sq n k r := by
  rw [sigma2Sq_div_sigma1Sq n k r hk (hk.trans hkr) (by omega)]
  have hp : 0 < (((n-r-1)*(n-k-1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < n-r-1) (by omega : 0 < n-k-1)
  rw [div_le_iff₀ hp]
  apply mul_le_mul_of_nonneg_left _ (sigma1Sq_nonneg _ _ _)
  exact_mod_cast Nat.mul_le_mul (by omega : r-1 ≤ n-r-1) (by omega : k-1 ≤ n-k-1)

def changeSq (U : Finset α) (k : ℕ) (F : Finset (Finset α)) (E : Finset α) : ℚ :=
  (dens (U \ E) k F - dens U k F)^2

lemma changeSq_nonneg (U : Finset α) (k : ℕ) (F : Finset (Finset α)) (E : Finset α) :
    0 ≤ changeSq U k F E := sq_nonneg _

lemma changeSq_spectral (U : Finset α) (k r : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r)
    (hU : 3*r ≤ U.card) (F : Finset (Finset α)) :
    expect U r (changeSq U k F) ≤
      sigma1Sq U.card k r * expect U k (fun T => (proj1 U k (ind F) T) ^ 2) +
      sigma2Sq U.card k r * expect U k (fun T => (projGe2 U k (ind F) T) ^ 2) := by
  apply le_trans _ (bipartite_spectral_bound U k r hk hkr (by omega) (ind F))
  apply le_of_eq
  apply mean_eq
  intro E hE
  unfold changeSq dens
  rw [bipartiteOp_sub_const U k r (by omega) (ind F) _ E hE, op_on_smaller hE]

theorem changeSq_small (U : Finset α) (k r : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r)
    (hU : 3*r ≤ U.card) (F : Finset (Finset α)) :
    expect U r (changeSq U k F) ≤ ratio U.card r ^ 2 := by
  refine (changeSq_spectral U k r hk hkr hU F).trans ?_
  have hs := sigma2_le_first _ _ _ hk hkr hU
  have hs' := sigma1_le _ _ _ hk hkr hU
  refine (add_le_add (mul_le_mul_of_nonneg_right hs' (mean_sq_nonneg _ _ _))
    (mul_le_mul_of_nonneg_right (hs.trans hs') (mean_sq_nonneg _ _ _))).trans ?_
  rw [← mul_add, pythagoras _ _ hk (by omega) F]
  exact mul_le_of_le_one_right (sq_nonneg _) ((sub_le_self _ (sq_nonneg _)).trans
    (dens_le_one _ _ (by omega) F))

private lemma adjust_gap {a D p : ℚ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hD' : D ≤ tol)
    (hp : D ≤ (1+tol/100)*p) :
    D^2*((1-10*tol)*a) + D^4*a ≤ (1-9*tol)*p^2*a := by
  have hs := pow_le_pow_left₀ hD hp 2
  have ht := pow_le_pow_left₀ hD hD' 2
  have h1 : D^2 * (1-10*tol) + D^4 ≤ (1-9*tol)*p^2 := by
    have h := mul_le_mul_of_nonneg_right ht (sq_nonneg D)
    unfold tol at *
    linarith only [h,hs,sq_nonneg p]
  linarith only [mul_le_mul_of_nonneg_right h1 ha]

theorem changeSq_gap (U : Finset α) (r : ℕ) (hr : 1 ≤ r) (hU : 3*r ≤ U.card)
    (F B : Finset (Finset α)) (hsh : ShadowOn U r F B)
    (hD : ratio U.card r ≤ tol) (hb : dens U (r-1) B ≤ 1-750*tol)
    {p : ℚ} (hp : ratio U.card r ≤ (1+tol/100)*p) :
    expect U r (changeSq U r F) ≤ (1-9*tol)*p^2*dens U r F := by
  have hq : q1 U.card r ≤ tol := by
    have hd : (0:ℚ) < ((U.card-r:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < U.card-r)
    exact le_trans (div_le_div_of_nonneg_left (by positivity) hd
      (by exact_mod_cast (show U.card-r ≤ U.card by omega))) hD
  have h1 := shadow_projection_gap U r hr hU F B hsh hq hb
  have h2 := expect_projGe2_sq_le_expect U r hr (by omega) (ind F)
    (fun T _ => ind_nonneg _ _) (fun T _ => ind_le_one _ _)
  refine (changeSq_spectral U r r hr le_rfl hU F).trans ?_
  refine le_trans ?_ (adjust_gap (dens_nonneg U r F) (ratio_nonneg U.card r) hD hp)
  exact add_le_add
    (mul_le_mul (sigma1_le _ _ _ hr le_rfl hU) h1 (mean_sq_nonneg _ _ _) (sq_nonneg _))
    (mul_le_mul (sigma2_bound U.card r hr (by omega)) h2 (mean_sq_nonneg _ _ _) (by positivity))

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]

lemma below_on_family (U : Finset α) (r : ℕ) (F : Finset (Finset α)) (c : ℚ)
    (z : Finset α → ℚ) (hz : ∀ E ∈ U.powersetCard r, 0 ≤ z E)
    (hm : expect U r z < c * dens U r F) :
    ∃ E ∈ U.powersetCard r, E ∈ F ∧ z E < c := by
  by_contra! hn
  unfold dens at hm
  rw [← mean_mul] at hm
  apply (not_le.mpr hm)
  apply mean_mono
  intro E he
  by_cases h : E ∈ F
  · simpa only [ind, if_pos h, mul_one] using hn E he h
  · simpa only [ind, if_neg h, mul_zero] using hz E he

private lemma budget {d p e D : ℚ} (hd : 0 < d) (hp : 0 < p) (he : 0 < e)
    (hsmall : D^2 ≤ tol * e^2 * d) :
    e^2 * ((1-9*tol)*p^2*d) + p^2 * (D^2 + D^2) <
      (e^2 * ((1-2*tol)*p)^2) * d := by
  have hx : 0 < e^2*p^2*d := by positivity
  have h := mul_le_mul_of_nonneg_left hsmall (sq_nonneg p)
  unfold tol at *
  linarith only [hx,h]

private lemma abs_lt_change {a b : ℚ} (hb : 0 < b) (h : a^2 < b^2) : |a| < b := by
  rw [abs_lt]
  constructor <;> nlinarith

theorem pick_edge (U : Finset α) (r : ℕ) (hr : 2 ≤ r) (hU : 3*r ≤ U.card)
    (F B L : Finset (Finset α)) (hsh : ShadowOn U r F B)
    (hD : ratio U.card r ≤ tol)
    {p e : ℚ} (hp : 0 < p) (he : 0 < e) (hd : 0 < dens U r F)
    (hp' : ratio U.card r ≤ (1+tol/100)*p)
    (hsmall : ratio U.card r ^ 2 ≤ tol * e^2 * dens U r F) :
    ∃ E ∈ U.powersetCard r, E ∈ F ∧
      dens U (r-1) L - e ≤ dens (U \ E) (r-1) L ∧
      dens (U \ E) (r-1) B ≤ dens U (r-1) B + e ∧
      (dens U (r-1) B ≤ 1-750*tol →
        dens U r F - (1-2*tol)*p ≤ dens (U \ E) r F) := by
  let ok : Prop := dens U (r-1) B ≤ 1-750*tol
  classical
  let X := if ok then changeSq U r F else fun _ : Finset α => (0 : ℚ)
  let Z := fun E => e^2 * X E +
    p^2 * (changeSq U (r-1) B E + changeSq U (r-1) L E)
  have hx : ∀ E, 0 ≤ X E := by
    intro E
    unfold X
    split
    · exact changeSq_nonneg _ _ _ _
    · exact le_rfl
  have hz : ∀ E ∈ U.powersetCard r, 0 ≤ Z E := by
    intro E _
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hx E))
      (mul_nonneg (sq_nonneg _) (add_nonneg (changeSq_nonneg _ _ _ _)
        (changeSq_nonneg _ _ _ _)))
  have hxb : expect U r X ≤ (1-9*tol)*p^2*dens U r F := by
    unfold X
    split
    · exact changeSq_gap U r (by omega) hU F B hsh hD ‹ok› hp'
    · rw [mean_const U r (by omega)]
      exact mul_nonneg (mul_nonneg (by norm_num [tol]) (sq_nonneg _)) hd.le
  have hzb : expect U r Z < (e^2 * ((1-2*tol)*p)^2) * dens U r F := by
    unfold Z
    rw [mean_add, mean_mul, mean_mul, mean_add]
    apply lt_of_le_of_lt _ (budget hd hp he hsmall)
    exact add_le_add (mul_le_mul_of_nonneg_left hxb (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (add_le_add
        (changeSq_small U (r-1) r (by omega) (by omega) hU B)
        (changeSq_small U (r-1) r (by omega) (by omega) hU L)) (sq_nonneg _))
  obtain ⟨E,heU,hEF,hEZ⟩ := below_on_family U r F _ Z hz hzb
  have hzn : 0 ≤ e^2 * X E := mul_nonneg (sq_nonneg _) (hx E)
  have hc := add_nonneg (changeSq_nonneg U (r-1) B E) (changeSq_nonneg U (r-1) L E)
  have hxe : X E < ((1-2*tol)*p)^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg e)
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg p) hc)) hEZ
  have hsum : changeSq U (r-1) B E + changeSq U (r-1) L E < e^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
    apply lt_of_lt_of_le (lt_of_le_of_lt (le_add_of_nonneg_left hzn) hEZ)
    rw [mul_pow,mul_comm (p^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg e)
      (by norm_num [tol])) (sq_nonneg p)
  have hB := abs_lt_change he (lt_of_le_of_lt
    (le_add_of_nonneg_right (changeSq_nonneg U (r-1) L E)) hsum)
  have hL := abs_lt_change he (lt_of_le_of_lt
    (le_add_of_nonneg_left (changeSq_nonneg U (r-1) B E)) hsum)
  refine ⟨E,heU,hEF,?_,?_,?_⟩
  · linarith only [(abs_lt.mp hL).1]
  · linarith only [(abs_lt.mp hB).2]
  · intro hgood
    have hX : (dens (U \ E) r F - dens U r F)^2 < ((1-2*tol)*p)^2 := by
      simpa only [X,if_pos (show ok from hgood), changeSq] using hxe
    have hx' := abs_lt_change (mul_pos (by norm_num [tol] : 0 < 1-2*tol) hp) hX
    linarith only [(abs_lt.mp hx').1]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

def allowance (b : ℕ) : ℚ := 100*tol/((b : ℚ)+1)

lemma allowance_pos (b : ℕ) : 0 < allowance b := by
  unfold allowance tol
  positivity

lemma total_allowance (b : ℕ) : ((b : ℚ)+1)*allowance b = 100*tol := by
  unfold allowance
  field_simp

/-- The original outside host and number of required deletions. -/
structure Budget (r s b N : ℕ) : Prop where
  rank : 2 ≤ r
  small : 10^70 * (b+1) ≤ s
  low : r*s ≤ 2*N
  high : N ≤ 4*r*s

namespace Budget
variable {r s b N M i : ℕ}

lemma s_pos (a : Budget r s b N) : 0 < s := by
  have := a.small
  omega

lemma N_pos (a : Budget r s b N) : 0 < N := by
  have hr := a.rank
  have := Nat.mul_pos (by omega : 0 < r) a.s_pos
  have := a.low
  omega

lemma p_pos (a : Budget r s b N) : 0 < q1 N r := by
  have hr := a.rank
  have hn := a.N_pos
  have hr' : 0 < r := by omega
  unfold q1
  positivity

lemma p_lower (a : Budget r s b N) : 1 / (4*(s:ℚ)) ≤ q1 N r := by
  have hs : 0 < (s:ℚ) := by exact_mod_cast a.s_pos
  have hn : 0 < (N:ℚ) := by exact_mod_cast a.N_pos
  unfold q1
  rw [div_le_div_iff₀ (by positivity) hn,one_mul]
  have hh : (N:ℚ) ≤ 4*r*s := by exact_mod_cast a.high
  linarith only [hh]

lemma p_upper (a : Budget r s b N) : q1 N r ≤ 2 / (s:ℚ) := by
  have hs : 0 < (s:ℚ) := by exact_mod_cast a.s_pos
  have hn : 0 < (N:ℚ) := by exact_mod_cast a.N_pos
  unfold q1
  rw [div_le_div_iff₀ hn hs]
  exact_mod_cast a.low

lemma p_tiny (a : Budget r s b N) : ((b:ℚ)+1)*q1 N r ≤ tol/1000 := by
  have hs : 0 < (s:ℚ) := by exact_mod_cast a.s_pos
  have hh : (10:ℚ)^70*((b:ℚ)+1) ≤ s := by exact_mod_cast a.small
  apply le_trans (mul_le_mul_of_nonneg_left a.p_upper (by positivity : (0:ℚ) ≤ (b:ℚ)+1))
  rw [← mul_div_assoc,div_le_iff₀ hs]
  unfold tol
  linarith only [hh,hs]

lemma load (a : Budget r s b N) (hi : i ≤ b) :
    10^70*((i+1)*r) ≤ 2*N := by
  have h := Nat.mul_le_mul_right r ((Nat.mul_le_mul_left (10^70)
    (Nat.add_le_add_right hi 1)).trans a.small)
  rw [Nat.mul_assoc, Nat.mul_comm s r] at h
  exact h.trans a.low

lemma room (a : Budget r s b N) (hi : i ≤ b) (hM : M+i*r = N) :
    3*r ≤ M := by
  have h := a.load hi
  rw [Nat.add_mul,one_mul] at h
  omega

lemma comparison (a : Budget r s b N) (hi : i ≤ b) (hM : M+i*r = N) :
    ratio M r ≤ (1+tol/100)*q1 N r := by
  have hh := a.room hi hM
  have hr := a.rank
  have hp : (0:ℚ) < ((M-r:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < M-r)
  have hn : (0:ℚ) < N := by exact_mod_cast a.N_pos
  have h : (10:ℚ)^70*(((i:ℚ)+1)*r) ≤ 2*N := by exact_mod_cast a.load hi
  have h' : (M:ℚ)+i*(r:ℚ) = N := by exact_mod_cast hM
  have hmn : (N:ℚ) ≤ (1+tol/100)*((M-r:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega : r ≤ M)]
    unfold tol
    linarith only [h,h',hn]
  unfold ratio q1
  rw [← mul_div_assoc, div_le_div_iff₀ hp hn]
  linarith only [mul_le_mul_of_nonneg_left hmn (Nat.cast_nonneg (α := ℚ) r)]

lemma small_ratio (a : Budget r s b N) (hi : i ≤ b) (hM : M+i*r = N) :
    ratio M r ≤ 3/(s:ℚ) := by
  have hs : (0:ℚ) < s := by exact_mod_cast a.s_pos
  have h := a.comparison hi hM
  refine h.trans ((mul_le_mul_of_nonneg_left a.p_upper
    (by norm_num [tol] : 0 ≤ 1+tol/100)).trans ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [tol]) hs.le

lemma tiny_ratio (a : Budget r s b N) (hi : i ≤ b) (hM : M+i*r = N) :
    ratio M r ≤ tol := by
  have hs : (0:ℚ) < s := by exact_mod_cast a.s_pos
  have h : (10:ℚ)^70 ≤ s := by
    exact_mod_cast (show 10^70 ≤ s by have := a.small; omega)
  apply (a.small_ratio hi hM).trans
  rw [div_le_iff₀ hs]
  unfold tol
  linarith

/-- Minimum edge density used for an escape, even on the final step. -/
def floorD (s b : ℕ) : ℚ := tol / 100 * ((b : ℚ)+1) / s

lemma floorD_pos (a : Budget r s b N) : 0 < floorD s b := by
  have hs : (0:ℚ) < s := by exact_mod_cast a.s_pos
  unfold floorD tol
  positivity

lemma small_error (a : Budget r s b N) (hi : i ≤ b) (hM : M+i*r = N) :
    ratio M r ^ 2 ≤ tol * allowance b ^ 2 * floorD s b := by
  have hs : (0:ℚ) < s := by exact_mod_cast a.s_pos
  have hb : (0:ℚ) < (b:ℚ)+1 := by positivity
  have h : (10:ℚ)^70*((b:ℚ)+1) ≤ s := by exact_mod_cast a.small
  apply (pow_le_pow_left₀ (ratio_nonneg _ _) (a.small_ratio hi hM) 2).trans
  unfold allowance floorD tol
  field_simp
  linarith only [h,hb]

lemma floorD_le (a : Budget r s b N) (hb : 1 ≤ b) :
    floorD s b ≤ tol * (b:ℚ) * q1 N r := by
  have hs : (0:ℚ) < s := by exact_mod_cast a.s_pos
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  apply le_trans _ (mul_le_mul_of_nonneg_left a.p_lower
    (show 0 ≤ tol * (b:ℚ) by unfold tol; positivity))
  unfold floorD tol
  field_simp
  linarith

end Budget
end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]
variable {r s b i : ℕ} {Y U : Finset α} {F L B : Finset (Finset α)}

structure Pack (Y : Finset α) (F : Finset (Finset α)) (r i : ℕ) (U : Finset α) : Prop where
  smaller : U ⊆ Y
  size : U.card + i*r = Y.card
  edges : ∃ M ⊆ F, M.card = i ∧ (M : Set (Finset α)).Pairwise Disjoint ∧
    ∀ E ∈ M, E ⊆ Y ∧ Disjoint E U

omit [DecidableEq α] in
lemma empty_pack (Y : Finset α) (F : Finset (Finset α)) (r : ℕ) : Pack Y F r 0 Y :=
  ⟨Subset.rfl,by simp,∅,empty_subset _,rfl,by simp,by simp⟩

lemma Pack.next (h : Pack Y F r i U) (hr : 1 ≤ r) (E : Finset α)
    (he : E ∈ U.powersetCard r) (heF : E ∈ F) :
    Pack Y F r (i+1) (U \ E) := by
  obtain ⟨heU,hc⟩ := mem_powersetCard.mp he
  obtain ⟨M,hM,hMc,hpair,hdis⟩ := h.edges
  have hne : E.Nonempty := card_pos.mp (by omega)
  have hd : ∀ A ∈ M, Disjoint E A :=
    fun A hA => (hdis A hA).2.symm.mono_left heU
  have hem : E ∉ M := fun hh => hne.ne_empty ((disjoint_self_iff_empty E).mp (hd E hh))
  refine ⟨sdiff_subset.trans h.smaller,?_,insert E M,insert_subset heF hM,
    by rw [card_insert_of_notMem hem,hMc],?_,?_⟩
  · have := card_le_card heU
    have := h.size
    rw [card_sdiff_of_subset heU,Nat.add_mul,one_mul]
    omega
  · rw [coe_insert,Set.pairwise_insert_of_symm]
    exact ⟨hpair,fun A hA _ => hd A hA⟩
  · intro A hA
    rcases mem_insert.mp hA with rfl|hA
    · exact ⟨heU.trans h.smaller,disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)⟩
    exact ⟨(hdis A hA).1,(hdis A hA).2.mono_right sdiff_subset⟩

/-- Inputs for the iterative deletion. -/
structure Start (Y : Finset α) (F B L : Finset (Finset α)) (r s b : ℕ) : Prop where
  budget : Budget r s b Y.card
  shadow : ShadowOn Y r F B
  first : (1-tol)*(b:ℚ)*q1 Y.card r ≤ dens Y r F
  none : b = 0 → Budget.floorD s b ≤ dens Y r F
  common : 1-1100*tol ≤ dens Y (r-1) L
  other : 1 ≤ b → dens Y (r-1) B ≤ 1-900*tol

structure Tracked (Y : Finset α) (F B L : Finset (Finset α))
    (r b i : ℕ) (U : Finset α) : Prop where
  pack : Pack Y F r i U
  edges : dens Y r F - i*((1-2*tol)*q1 Y.card r) ≤ dens U r F
  common : dens Y (r-1) L - i*allowance b ≤ dens U (r-1) L
  other : dens U (r-1) B ≤ dens Y (r-1) B + i*allowance b

lemma Tracked.floor (ht : Tracked Y F B L r b i U) (h : Start Y F B L r s b)
    (hi : i ≤ b) : Budget.floorD s b ≤ dens U r F := by
  apply le_trans _ ht.edges
  by_cases hz : b = 0
  · rw [show i = 0 by omega, Nat.cast_zero,zero_mul,sub_zero]
    exact h.none hz
  apply (h.budget.floorD_le (by omega)).trans
  have hi' : (i:ℚ) ≤ b := by exact_mod_cast hi
  have hnon : 0 ≤ (1-2*tol)*q1 Y.card r :=
    mul_nonneg (by norm_num [tol]) h.budget.p_pos.le
  linarith only [h.first,mul_le_mul_of_nonneg_right hi' hnon]

lemma Tracked.select (ht : Tracked Y F B L r b i U) (h : Start Y F B L r s b)
    (hi : i ≤ b) :
    ∃ E ∈ U.powersetCard r, E ∈ F ∧
      dens U (r-1) L - allowance b ≤ dens (U \ E) (r-1) L ∧
      dens (U \ E) (r-1) B ≤ dens U (r-1) B + allowance b ∧
      (1 ≤ b → dens U r F - (1-2*tol)*q1 Y.card r ≤ dens (U \ E) r F) := by
  have a := h.budget
  have hs := ht.pack.size
  have hd := ht.floor h hi
  have hp := a.small_error hi hs
  have he := hp.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg tol_pos.le (sq_nonneg _)))
  obtain ⟨E,hE,heF,hL,hB,hT⟩ := pick_edge U r a.rank (a.room hi hs)
    F B L (h.shadow.restrict ht.pack.smaller) (a.tiny_ratio hi hs) a.p_pos (allowance_pos b)
    (lt_of_lt_of_le a.floorD_pos hd) (a.comparison hi hs) he
  refine ⟨E,hE,heF,hL,hB,fun hb => hT ?_⟩
  have hle : (i:ℚ) ≤ (b:ℚ)+1 := by exact_mod_cast (show i ≤ b+1 by omega)
  linarith only [h.other hb,ht.other,mul_le_mul_of_nonneg_right hle (allowance_pos b).le,
    total_allowance b,tol_pos]

lemma Start.track (h : Start Y F B L r s b) (i : ℕ) (hi : i ≤ b) :
    ∃ U, Tracked Y F B L r b i U := by
  induction i with
  | zero => exact ⟨Y,empty_pack Y F r,by simp,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨U,ht⟩ := ih (by omega)
    obtain ⟨E,hE,heF,hL,hB,hT⟩ := ht.select h (by omega)
    refine ⟨U \ E,ht.pack.next (by have := h.budget.rank; omega) E hE heF,?_,?_,?_⟩
    · rw [Nat.cast_succ]
      linarith only [ht.edges,hT (by omega)]
    · rw [Nat.cast_succ]
      linarith only [ht.common,hL]
    · rw [Nat.cast_succ]
      linarith only [ht.other,hB]

/-- Select all b+1 escapes and leave a host with enough common links
to invoke the rank-independent dense matching theorem. -/
theorem Start.pack (h : Start Y F B L r s b) :
    ∃ U, Pack Y F r (b+1) U ∧ 1-1/100000000 < dens U (r-1) L := by
  obtain ⟨U,ht⟩ := h.track b le_rfl
  obtain ⟨E,hE,heF,hL,_,_⟩ := ht.select h le_rfl
  refine ⟨U \ E,ht.pack.next (by have := h.budget.rank; omega) E hE heF,?_⟩
  have h1 := h.common
  have h2 := total_allowance b
  have h3 := ht.common
  unfold tol at h1 h2
  linarith only [h1,h2,h3,hL]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]

theorem augment (C : Finset α) (F M K : Finset (Finset α))
    (hm : M ⊆ F) (hc : C.card = K.card)
    (hM : (M : Set (Finset α)).Pairwise Disjoint)
    (hK : (K : Set (Finset α)).Pairwise Disjoint)
    (hmk : ∀ E ∈ M, ∀ T ∈ K, Disjoint E T)
    (hcm : ∀ c ∈ C, ∀ E ∈ M, c ∉ E)
    (hck : ∀ c ∈ C, ∀ T ∈ K, c ∉ T)
    (hjoin : ∀ c ∈ C, ∀ T ∈ K, insert c T ∈ F) :
    F.HasHypergraphMatching (M.card + C.card) := by
  induction C using Finset.induction_on generalizing M K with
  | empty => exact ⟨M,hm,by simp,hM⟩
  | @insert x C hx ih =>
    rw [card_insert_of_notMem hx] at hc ⊢
    obtain ⟨T,hT⟩ := card_pos.mp (by omega : 0 < K.card)
    let E := insert x T
    have hxm : ∀ B ∈ M, x ∉ B := hcm x (mem_insert_self _ _)
    have hne : E ∉ M := fun h => hxm _ h (mem_insert_self _ _)
    have hrest : F.HasHypergraphMatching ((insert E M).card + C.card) := by
      refine ih (insert E M) (K.erase T) (insert_subset (hjoin x (mem_insert_self _ _) T hT) hm)
        (by rw [card_erase_of_mem hT]; omega) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [coe_insert,Set.pairwise_insert_of_symm]
        exact ⟨hM, fun B hB _ => disjoint_insert_left.mpr
          ⟨hxm B hB,(hmk B hB T hT).symm⟩⟩
      · intro U hU V hV
        exact hK (mem_of_mem_erase hU) (mem_of_mem_erase hV)
      · intro B hB U hU
        obtain ⟨hne',hU'⟩ := mem_erase.mp hU
        rcases mem_insert.mp hB with rfl|hB
        · exact disjoint_insert_left.mpr ⟨hck x (mem_insert_self _ _) U hU',hK hT hU' hne'.symm⟩
        exact hmk B hB U hU'
      · intro c hcc A hA
        have hcc' : c ∈ insert x C := mem_insert_of_mem hcc
        rcases mem_insert.mp hA with rfl|hA
        · have hcne : c ≠ x := fun h => hx (h ▸ hcc)
          exact fun h => (mem_insert.mp h).elim hcne (hck c hcc' T hT)
        exact hcm c hcc' A hA
      · intro c hcc U hU
        exact hck c (mem_insert_of_mem hcc) U (mem_of_mem_erase hU)
      · intro c hcc U hU
        exact hjoin c (mem_insert_of_mem hcc) U (mem_of_mem_erase hU)
    rw [card_insert_of_notMem hne] at hrest
    rwa [show M.card+(C.card+1) = M.card+1+C.card by omega]

theorem dense_of_dens (U : Finset α) (p g : ℕ) (hp : 1 ≤ p) (hg : 2 ≤ g)
    (hU : 4*(p*g) + (g-1) ≤ 4*U.card) (L : Finset (Finset α))
    (hd : 1 - 1/100000000 < dens U p L) :
    ((U.powersetCard p).filter (· ∈ L)).HasHypergraphMatching g := by
  have he : g-1+1 = g := by omega
  have hr : p ≤ U.card := (Nat.le_mul_of_pos_right p (by omega : 0 < g)).trans (by omega)
  have hden : 0 < (U.card.choose p : ℚ) := by exact_mod_cast Nat.choose_pos hr
  have hbb : ((U.powersetCard p).filter (· ∈ L)).card ≤ U.card.choose p := by
    rw [← card_powersetCard]
    exact card_filter_le _ _
  have hnum : 100000000 * (U.card.choose p - ((U.powersetCard p).filter (· ∈ L)).card)
      < U.card.choose p := by
    rw [dens_card,lt_div_iff₀ hden] at hd
    have h' : (100000000:ℚ) *
        ((U.card.choose p:ℚ) - ((U.powersetCard p).filter (· ∈ L)).card) < U.card.choose p := by
      linarith only [hd]
    rw [← Nat.cast_sub hbb] at h'
    exact_mod_cast h'
  have h := dense_matching U p hp (g-1) (by omega) (by rwa [he]) L hnum
  rwa [he] at h

/-- Finish the matching by pairing each common link set with one center. -/
theorem Start.complete {r s b : ℕ} {Y : Finset α} {F B L : Finset (Finset α)}
    (h : Start Y F B L r s b) (C : Finset α) (hg : 2 ≤ C.card)
    (hs : C.card + b = s) (hd : Disjoint C Y)
    (hsize : 4*(r*(s+1)) + s ≤ 4*(Y.card+C.card))
    (hL : ∀ c ∈ C, ∀ T ∈ Y.powersetCard (r-1), T ∈ L → insert c T ∈ F) :
    F.HasHypergraphMatching (s+1) := by
  obtain ⟨U,hu,hden⟩ := h.pack
  have hr := h.budget.rank
  have hroom : 4*((r-1)*C.card)+(C.card-1) ≤ 4*U.card := by
    have hu' := hu.size
    have heq : r*(s+1) = (b+1)*r+(r-1)*C.card+C.card := by
      rw [← hs]
      have he : r*C.card = (r-1)*C.card+C.card := by
        rw [← Nat.succ_mul, show (r-1).succ = r by omega]
      rw [show C.card+b+1=C.card+(b+1) by omega,Nat.mul_add,he,Nat.mul_comm r (b+1)]
      omega
    omega
  obtain ⟨K,hK,hc,hpair⟩ := dense_of_dens U (r-1) C.card (by omega) hg hroom L hden
  obtain ⟨M,hM,hmc,hpm,hdis⟩ := hu.edges
  have hk : ∀ T ∈ K, T ⊆ U := fun T ht =>
    (mem_powersetCard.mp (mem_filter.mp (hK ht)).1).1
  have ha := augment C F M K hM hc.symm hpm hpair
    (fun E he T ht => (hdis E he).2.mono_right (hk T ht))
    (fun _ hC A hA h' => disjoint_left.mp hd hC ((hdis A hA).1 h'))
    (fun _ hC T ht h' => disjoint_left.mp hd hC ((hk T ht).trans hu.smaller h'))
    (fun c hC T ht => hL c hC T (mem_powersetCard.mpr
      ⟨(hk T ht).trans hu.smaller,(mem_powersetCard.mp (mem_filter.mp (hK ht)).1).2⟩)
      (mem_filter.mp (hK ht)).2)
  rwa [show s+1 = M.card+C.card by omega]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

/-- Summation of Pascal's rule as in PolyStabilityLean.choose_window. -/
private lemma window (a b r : ℕ) (hr : 1 ≤ r) :
    a.choose r + b * a.choose (r-1) ≤ (a+b).choose r ∧
    (a+b).choose r ≤ a.choose r + b * (a+b-1).choose (r-1) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  induction b with
  | zero => simp
  | succ b ih =>
    have step := Nat.choose_succ_succ' (a+b) p
    have mono := Nat.choose_le_choose p (show a ≤ a+b by omega)
    have last := Nat.mul_le_mul_left b (Nat.choose_le_choose p (show a+b-1 ≤ a+b by omega))
    rw [show a+(b+1)=a+b+1 by omega, Nat.add_one_sub_one, Nat.succ_mul,Nat.succ_mul]
    omega

lemma choose_drop {a b N r : ℕ} (he : a+b = N) (hr : 1 ≤ r) (hn : r ≤ N) :
    (1 - b * q1 N r) * (N.choose r : ℚ) ≤ (a.choose r : ℚ) := by
  have h1 := (window a b r hr).2
  rw [he] at h1
  have h2 : (N.choose r:ℚ) ≤ a.choose r + (b:ℚ) * (N-1).choose (r-1) := by
    exact_mod_cast h1
  have hc : (N.choose r:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have e : ((N-1).choose (r-1):ℚ) = q1 N r * N.choose r :=
    (div_eq_iff hc).mp (choose_pred_eq_mul_div _ _ hr hn)
  rw [e] at h2
  linarith only [h2]

lemma choose_gain {a b N r : ℕ} (he : a+b = N) (hr : 1 ≤ r) (ha : r ≤ a) :
    (b:ℚ) * q1 N r * (1 - b * q1 N r) * (N.choose r : ℚ) ≤
      (N.choose r : ℚ) - a.choose r := by
  have h1 := (window a b r hr).1
  rw [he] at h1
  have h2 : (a.choose r:ℚ)+(b:ℚ)*a.choose (r-1) ≤ N.choose r := by exact_mod_cast h1
  have h3 : q1 N r ≤ q1 a r :=
    div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast (by omega : a ≤ N))
  have hc : (a.choose r:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  have h4 : q1 N r * a.choose r ≤ (a.choose (r-1):ℚ) := by
    apply (mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℚ) ≤ a.choose r)).trans
    rw [show q1 a r * a.choose r = ((a-1).choose (r-1):ℚ) from
      ((div_eq_iff hc).mp (choose_pred_eq_mul_div _ _ hr ha)).symm]
    exact_mod_cast Nat.choose_le_choose (r-1) (Nat.sub_le a 1)
  have hp := choose_drop he hr (by omega : r ≤ N)
  linarith only [h2,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℚ) b),
    mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg (α := ℚ) b) (q1_nonneg N r))]

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- One-sided comparison also comparing different functions on the two hosts. -/
theorem mean_transfer {V U : Finset α} {b k : ℕ} (hvu : V ⊆ U)
    (he : V.card+b = U.card) (hk : 1 ≤ k) (hkv : k ≤ V.card)
    (f g : Finset α → ℚ)
    (hf : ∀ T ∈ V.powersetCard k, 0 ≤ f T)
    (hf' : ∀ T ∈ V.powersetCard k, f T ≤ 1)
    (hg : ∀ T ∈ U.powersetCard k, 0 ≤ g T)
    (h : ∀ T ∈ V.powersetCard k, f T ≤ g T) :
    expect V k f - b * q1 U.card k ≤ expect U k g := by
  have hku := hkv.trans (card_le_card hvu)
  have hV : 0 < (V.card.choose k:ℚ) := by exact_mod_cast Nat.choose_pos hkv
  have hU : 0 < (U.card.choose k:ℚ) := by exact_mod_cast Nat.choose_pos hku
  have hvs : V.powersetCard k ⊆ U.powersetCard k := by
    intro T ht
    obtain ⟨hT,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hT.trans hvu,hc⟩
  have hsum : (∑ T ∈ V.powersetCard k, f T) ≤ ∑ T ∈ U.powersetCard k, g T :=
    (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg hvs (fun T hT _ => hg T hT))
  have h1 := mean_nonneg hf
  have h2 : expect V k f ≤ 1 :=
    (mean_mono hf').trans (mean_const V k hkv 1).le
  have h3 : expect V k f * V.card.choose k ≤ ∑ T ∈ U.powersetCard k, g T := by
    unfold expect
    rwa [div_mul_cancel₀ _ hV.ne']
  have h4 := mul_le_mul_of_nonneg_left (choose_drop he hk hku) h1
  let d := (b:ℚ) * q1 U.card k
  have hd : 0 ≤ d := mul_nonneg (by positivity) (q1_nonneg _ _)
  have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hd hU.le)
  unfold d at h5
  rw [show expect U k g = (∑ T ∈ U.powersetCard k, g T) / (U.card.choose k:ℚ) by rfl,
    le_div_iff₀ hU]
  linarith only [h3,h4,h5]

theorem dens_transfer {V U : Finset α} {b k : ℕ} (hvu : V ⊆ U)
    (he : V.card+b = U.card) (hk : 1 ≤ k) (hkv : k ≤ V.card)
    (A : Finset (Finset α)) :
    dens V k A - b * q1 U.card k ≤ dens U k A ∧
      dens U k A ≤ dens V k A + b * q1 U.card k := by
  have hku := hkv.trans (card_le_card hvu)
  have h := mean_transfer hvu he hk hkv (holes A) (holes A)
    (by intro T _; unfold holes; split <;> norm_num)
    (by intro T _; unfold holes; split <;> norm_num)
    (by intro T _; unfold holes; split <;> norm_num) (fun _ _ => le_rfl)
  rw [missing_dens V k hkv,missing_dens U k hku] at h
  exact ⟨mean_transfer hvu he hk hkv (ind A) (ind A)
    (fun T _ => ind_nonneg _ _) (fun T _ => ind_le_one _ _)
    (fun T _ => ind_nonneg _ _) (fun _ _ => le_rfl),by linarith only [h]⟩

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {n r s : ℕ} {S : Finset (Fin n)} {F : Finset (Finset (Fin n))}

structure Violation (r s : ℕ) (S : Finset (Fin n)) (F : Finset (Finset (Fin n))) : Prop where
  rank : 3 ≤ r
  count : 2 ≤ s
  card : S.card = s
  size : 4*(r*(s+1))+s ≤ 4*n
  upper : n ≤ 2*(r*(s+1))
  uniform : ∀ E ∈ F, E.card = r
  free : ¬ F.HasHypergraphMatching (s+1)
  beats : n.choose r - (n-s).choose r < F.card

lemma Violation.room (h : Violation r s S F) : r*(s+1) ≤ n := by
  have := h.size
  omega

lemma Violation.outside (h : Violation r s S F) : (Sᶜ).card = n-s ∧ r ≤ (Sᶜ).card := by
  have hn := h.room
  have h1 := Nat.mul_le_mul_right s (by have := h.rank; omega : 1 ≤ r)
  rw [Nat.mul_add,Nat.mul_one] at hn
  rw [card_compl,h.card,Fintype.card_fin]
  omega

lemma Violation.limits (h : Violation r s S F) :
    r*s ≤ 2*(n-s) ∧ n ≤ 4*r*s := by
  have h1 := Nat.mul_le_mul_right s (by have := h.rank; omega : 2 ≤ r)
  have h2 := Nat.mul_le_mul_left r (by have := h.count; omega : 1 ≤ s)
  have hn := h.room
  have hn' := h.upper
  rw [Nat.mul_add,Nat.mul_one] at hn hn'
  rw [Nat.mul_assoc 4 r s]
  omega

lemma Violation.esc (h : Violation r s S F) :
    (missingSingleCenter F S r).card < (escEdges F S).card := by
  by_contra! hg
  exact (not_le.mpr h.beats) (card_le_star_of_esc_le_missing F h.uniform S h.card hg)

lemma Violation.holes_lb (h : Violation r s S F) :
    (n-s).choose (r-1) < 11 * (missingSingleCenter F S r).card := by
  by_contra! hh
  apply (not_le.mpr h.beats)
  have hn := h.room
  have hs := h.count
  by_cases hs4 : 4 ≤ s
  · exact (universal_star_stability h.rank hs4 hn F h.uniform h.free S h.card (by omega)).2
  interval_cases s
  · exact (universal_star_stability_s2 h.rank hn F h.uniform h.free S h.card hh).2
  · exact (universal_star_stability_s3 h.rank hn F h.uniform h.free S h.card (by omega)).2

lemma Violation.esc_eq (h : Violation r s S F) :
    dens Sᶜ r F = ((escEdges F S).card : ℚ) / (n-s).choose r := by
  have eq : ((Sᶜ).powersetCard r).filter (· ∈ F) = escEdges F S := by
    ext T
    simp only [escEdges, mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨ht,_⟩,hf⟩
      exact ⟨hf,disjoint_compl_right.mono_right ht⟩
    · rintro ⟨hf,hd⟩
      exact ⟨⟨fun i hi => mem_compl.mpr (fun his => disjoint_left.mp hd his hi),h.uniform T hf⟩,hf⟩
  rw [dens_card,eq,h.outside.1]

lemma Violation.charge (h : Violation r s S F) :
    ((missingSingleCenter F S r).card : ℚ) <
      4*(s:ℚ)*dens Sᶜ r F*((n-s).choose (r-1)) := by
  have hs := h.count
  have hr := h.rank
  have hn : r ≤ n-s := h.outside.1 ▸ h.outside.2
  have h1 : (n-s).choose r ≤ 4*s*(n-s).choose (r-1) := by
    have h2 := Nat.choose_succ_right_eq (n-s) (r-1)
    rw [show r-1+1=r by omega] at h2
    have hn' := h.limits.2
    have h3 : n-s-(r-1) ≤ 4*s*r := by
      rw [Nat.mul_assoc,Nat.mul_comm s,← Nat.mul_assoc]
      omega
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
    rw [h2,Nat.mul_comm (4*s) _,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h3
  have hp : (0:ℚ) < (n-s).choose r := by exact_mod_cast Nat.choose_pos hn
  have h2 : ((n-s).choose r : ℚ) ≤ 4*s*((n-s).choose (r-1):ℚ) := by exact_mod_cast h1
  have h3 : ((missingSingleCenter F S r).card : ℚ) < (escEdges F S).card := by
    exact_mod_cast h.esc
  have he : dens Sᶜ r F * ((n-s).choose r:ℚ) = (escEdges F S).card := by
    rw [h.esc_eq, div_mul_cancel₀ _ hp.ne']
  linarith only [h3,he,mul_le_mul_of_nonneg_left h2 (dens_nonneg Sᶜ r F)]

lemma Violation.density_lb (h : Violation r s S F) :
    1 < 44*(s:ℚ)*dens Sᶜ r F := by
  have hn : r ≤ n-s := h.outside.1 ▸ h.outside.2
  have hc : (0:ℚ) < (n-s).choose (r-1) := by
    exact_mod_cast Nat.choose_pos (by omega : r-1 ≤ n-s)
  have h1 : ((n-s).choose (r-1):ℚ) < 11*(missingSingleCenter F S r).card := by
    exact_mod_cast h.holes_lb
  apply lt_of_mul_lt_mul_right _ hc.le
  linarith only [h.charge,h1]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {n r s : ℕ} {S : Finset (Fin n)} {F : Finset (Finset (Fin n))}

def linkAt (F : Finset (Finset (Fin n))) (i : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun T => insert i T ∈ F

lemma mem_linkAt {T : Finset (Fin n)} {i : Fin n} : T ∈ linkAt F i ↔ insert i T ∈ F := by
  simp [linkAt]

def good (S : Finset (Fin n)) (F : Finset (Finset (Fin n))) (r : ℕ) : Finset (Fin n) :=
  S.filter fun i => 1-1000*tol ≤ dens Sᶜ (r-1) (linkAt F i)

lemma good_subset (S : Finset (Fin n)) (F : Finset (Finset (Fin n))) (r : ℕ) :
    good S F r ⊆ S := filter_subset _ _

private lemma count_filter {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]

private lemma sum_bad_links (S : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (r : ℕ) (hr : 1 ≤ r) :
    ∑ i ∈ S, (((Sᶜ).powersetCard (r-1)).filter (fun T => insert i T ∉ F)).card =
      (missingSingleCenter F S r).card := by
  have hh := card_single_center_holes S Sᶜ F (r-1) disjoint_compl_right
  rw [union_compl,Nat.sub_add_cancel hr] at hh
  unfold missingSingleCenter
  rw [hh]
  simp_rw [count_filter]
  rw [sum_comm]

private lemma missing_link_eq (S : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (p : ℕ) (hp : p ≤ (Sᶜ).card) (i : Fin n) :
    ((((Sᶜ).powersetCard p).filter (fun T => insert i T ∉ F)).card:ℚ) =
      (1-dens Sᶜ p (linkAt F i))*((Sᶜ).card.choose p) := by
  have hc : (0:ℚ) < (Sᶜ).card.choose p := by exact_mod_cast Nat.choose_pos hp
  rw [← missing_dens _ _ hp]
  unfold expect holes
  rw [div_mul_cancel₀ _ hc.ne']
  rw [← sum_boole]
  apply sum_congr rfl
  intro T _
  simp only [mem_linkAt,ite_not]

lemma Violation.bad_bound (h : Violation r s S F) :
    ((S \ good S F r).card : ℚ) * (1000*tol) < 4*s*dens Sᶜ r F := by
  have hc : (0:ℚ) < (n-s).choose (r-1) := by
    have hn := h.outside.2
    rw [h.outside.1] at hn
    exact_mod_cast Nat.choose_pos (by omega : r-1 ≤ n-s)
  apply lt_of_mul_lt_mul_right _ hc.le
  refine lt_of_le_of_lt ?_ h.charge
  rw [← sum_bad_links S F r (by have := h.rank;omega), Nat.cast_sum, mul_assoc,
    ← nsmul_eq_mul, ← sum_const]
  have hb : S \ good S F r ⊆ S := sdiff_subset
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb
    (fun i _ _ => Nat.cast_nonneg (α := ℚ) _))
  apply sum_le_sum
  intro i hi
  have hbad := (mem_sdiff.mp hi).2
  have hsi := (mem_sdiff.mp hi).1
  have hlt : dens Sᶜ (r-1) (linkAt F i) < 1-1000*tol :=
    lt_of_not_ge fun hh => hbad (mem_filter.mpr ⟨hsi,hh⟩)
  rw [missing_link_eq _ _ _ (by have := h.outside.2; omega),h.outside.1]
  exact mul_le_mul_of_nonneg_right (by linarith only [hlt]) hc.le

lemma Violation.few_bad (h : Violation r s S F)
    (ha : dens Sᶜ r F ≤ (1:ℚ)/10^90) :
    10^70 * ((S \ good S F r).card+1) ≤ s := by
  have h1 := h.density_lb
  have h2 := h.bad_bound
  have h3 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℚ) s)
  unfold tol at h2
  have h4 : (10:ℚ)^70 * (((S \ good S F r).card : ℚ)+1) ≤ s := by
    linarith only [h1,h2,h3,Nat.cast_nonneg (α := ℚ) s]
  exact_mod_cast h4

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean
variable {n r s b : ℕ} {S C : Finset (Fin n)} {F : Finset (Finset (Fin n))}

lemma Violation.prefix_budget (h : Violation r s S F) (hC : C ⊆ S)
    (hc : C.card+b = s) (hb : 10^70*(b+1) ≤ s) :
    Budget r s b (Cᶜ).card := by
  have hsc := card_le_card hC
  have hsn := card_le_univ S
  rw [Fintype.card_fin,h.card] at hsn
  rw [card_compl,Fintype.card_fin]
  refine ⟨by have := h.rank; omega,hb,?_,?_⟩
  · have := h.limits.1
    omega
  · have := h.limits.2
    omega

lemma Violation.surplus (h : Violation r s S F) (Y : Finset (Fin n)) :
    Y.card.choose r < ((Y.powersetCard r).filter (· ∈ F)).card + (n-s).choose r := by
  let O := (univ : Finset (Fin n)).powersetCard r
  have hs : Y.powersetCard r ⊆ O := by
    intro T hT
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hT).2⟩
  have hh : F ⊆ (Y.powersetCard r).filter (· ∈ F) ∪ (O \ Y.powersetCard r) := by
    intro T hT
    by_cases he : T ∈ Y.powersetCard r
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hT⟩)
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,h.uniform T hT⟩,he⟩)
  have ht := (card_le_card hh).trans (card_union_le _ _)
  have hd : O.card = n.choose r := by unfold O; simp
  have hle := card_le_card hs
  rw [card_sdiff_of_subset hs,hd,card_powersetCard] at ht
  rw [hd,card_powersetCard] at hle
  have := h.beats
  omega

lemma Violation.start_density (h : Violation r s S F) (hc : C.card+b = s)
    (a : Budget r s b (Cᶜ).card) :
    (1-tol)*(b:ℚ)*q1 (Cᶜ).card r ≤ dens Cᶜ r F := by
  have hr := h.rank
  have hn := h.outside.2
  rw [h.outside.1] at hn
  have he : n-s+b = (Cᶜ).card := by rw [card_compl,Fintype.card_fin]; omega
  have hg := choose_gain he (by omega : 1 ≤ r) hn
  have hu : ((Cᶜ).card.choose r:ℚ) <
      ((((Cᶜ).powersetCard r).filter (· ∈ F)).card : ℚ) + (n-s).choose r := by
    exact_mod_cast h.surplus Cᶜ
  have hp := a.p_tiny
  have hn' := a.p_pos
  have hbp : (b:ℚ)*q1 (Cᶜ).card r ≤ tol := by linarith only [hp, hn',tol_pos]
  have hd : 0 < ((Cᶜ).card.choose r:ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ (Cᶜ).card)
  rw [dens_card,le_div_iff₀ hd]
  have h0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℚ) b) hn'.le) hd.le
  linarith only [hg,hu,mul_le_mul_of_nonneg_right hbp h0]

lemma Violation.floor_zero (h : Violation r s S F) (hC : C ⊆ S) (hc : C.card+b = s)
    (hz : b = 0) : Budget.floorD s b ≤ dens Cᶜ r F := by
  subst b
  have hcs : C = S := eq_of_subset_of_card_le hC (by rw [h.card]; omega)
  subst C
  have hs : (0:ℚ) < s := by exact_mod_cast (by have := h.count;omega : 0 < s)
  unfold Budget.floorD tol
  rw [div_le_iff₀ hs]
  push_cast
  linarith only [h.density_lb]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean
variable {n r s b : ℕ} {S C : Finset (Fin n)} {F : Finset (Finset (Fin n))}

/-- The usual left shifting condition. -/
def LeftClosed (F : Finset (Finset (Fin n))) : Prop :=
  ∀ T : Finset (Fin n), ∀ i j : Fin n, i < j → i ∉ T → j ∉ T →
    insert j T ∈ F → insert i T ∈ F

/-- Projection to sets that admit a one-point extension in the host. -/
def possible (Y : Finset (Fin n)) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  univ.filter fun T => ∃ v ∈ Y, v ∉ T ∧ insert v T ∈ F

lemma possible_shadow (Y : Finset (Fin n)) (F : Finset (Finset (Fin n))) (r : ℕ) :
    ShadowOn Y r F (possible Y F) := by
  intro T ht hf i hi
  exact mem_filter.mpr ⟨mem_univ _,i,(mem_powersetCard.mp ht).1 hi,notMem_erase _ _,
    by rwa [insert_erase hi]⟩

lemma LeftClosed.common (hl : LeftClosed F) (hn : C.Nonempty) :
    ∀ c ∈ C, ∀ T ∈ (Cᶜ).powersetCard (r-1),
      T ∈ linkAt F (C.max' hn) → insert c T ∈ F := by
  intro c hc T ht he
  have hdis : ∀ i ∈ C, i ∉ T :=
    fun _ hi hin => mem_compl.mp ((mem_powersetCard.mp ht).1 hin) hi
  have hE := mem_linkAt.mp he
  rcases (le_max' C c hc).eq_or_lt with hh|hh
  · rwa [hh]
  exact hl T c (C.max' hn) hh (hdis c hc) (hdis _ (max'_mem _ _)) hE

lemma LeftClosed.possible_link (hl : LeftClosed F) (hS : ∀ i ∈ S, ∀ j ∉ S, i < j)
    (hn : (S \ C).Nonempty) :
    ∀ T ∈ (Sᶜ).powersetCard (r-1), T ∈ possible Cᶜ F → T ∈ linkAt F ((S \ C).min' hn) := by
  intro T ht he
  let j := (S \ C).min' hn
  have hj : j ∈ S := (mem_sdiff.mp (min'_mem _ hn)).1
  have hjT : j ∉ T := fun h => mem_compl.mp ((mem_powersetCard.mp ht).1 h) hj
  obtain ⟨_,v,hv,hvT,hf⟩ := mem_filter.mp he
  have hle : j ≤ v := by
    by_cases hvs : v ∈ S
    · exact min'_le _ _ (mem_sdiff.mpr ⟨hvs,mem_compl.mp hv⟩)
    exact (hS j hj v hvs).le
  apply mem_linkAt.mpr
  change insert j T ∈ F
  rcases hle.eq_or_lt with hh|hh
  · rwa [hh]
  exact hl T j v hh hjT hvT hf

lemma Violation.transfers (h : Violation r s S F) (hC : C ⊆ S)
    (hc : C.card+b = s) (a : Budget r s b (Cᶜ).card)
    (A : Finset (Finset (Fin n))) :
    dens Sᶜ (r-1) A - 100*tol ≤ dens Cᶜ (r-1) A ∧
    dens Cᶜ (r-1) A ≤ dens Sᶜ (r-1) A + 100*tol := by
  have hr := h.rank
  have hout := h.outside.2
  have hsub : Sᶜ ⊆ Cᶜ := compl_le_compl hC
  have heq : (Sᶜ).card+b = (Cᶜ).card := by
    rw [h.outside.1,card_compl,Fintype.card_fin]
    rw [h.outside.1] at hout
    omega
  have hd := dens_transfer hsub heq (by omega : 1 ≤ r-1) (by omega) A
  have hsmall : (b:ℚ) * q1 (Cᶜ).card (r-1) ≤ 100*tol := by
    have hp : q1 (Cᶜ).card (r-1) ≤ q1 (Cᶜ).card r :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Nat.sub_le r 1)) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℚ) b),
      a.p_tiny,a.p_pos,tol_pos]
  constructor <;> linarith only [hd.1, hd.2,hsmall]

lemma Violation.start (h : Violation r s S F) (hl : LeftClosed F)
    (hS : ∀ i ∈ S, ∀ j ∉ S, i < j) (hdef : C = good S F r)
    (hn : C.Nonempty) (hc : C.card+b = s) (hb : 10^70*(b+1) ≤ s) :
    Start Cᶜ F (possible Cᶜ F) (linkAt F (C.max' hn)) r s b := by
  have hC : C ⊆ S := hdef.symm ▸ good_subset S F r
  have a := h.prefix_budget hC hc hb
  refine ⟨a,possible_shadow _ _ _,h.start_density hc a,h.floor_zero hC hc,?_,?_⟩
  · have hmem : C.max' hn ∈ good S F r := hdef ▸ max'_mem C hn
    have hd : 1-1000*tol ≤ dens Sᶜ (r-1) (linkAt F (C.max' hn)) :=
      (mem_filter.mp hmem).2
    have ht := (h.transfers hC hc a (linkAt F (C.max' hn))).1
    linarith only [hd,ht]
  · intro hb'
    have hbad : (S \ C).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hC,h.card]; omega)
    let j := (S \ C).min' hbad
    have hj : j ∈ S \ C := min'_mem _ hbad
    have hj' := (mem_sdiff.mp hj).2
    rw [hdef] at hj'
    have hlt : dens Sᶜ (r-1) (linkAt F j) < 1-1000*tol :=
      lt_of_not_ge fun hge => hj' (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hge⟩)
    have hsub : dens Sᶜ (r-1) (possible Cᶜ F) ≤ dens Sᶜ (r-1) (linkAt F j) := by
      apply mean_mono
      intro T ht
      by_cases he : T ∈ possible Cᶜ F
      · have he' : T ∈ linkAt F j := hl.possible_link hS hbad T ht he
        rw [ind,ind,if_pos he,if_pos he']
      rw [ind,if_neg he]
      exact ind_nonneg _ _
    have ht := (h.transfers hC hc a (possible Cᶜ F)).2
    linarith only [hsub,hlt,ht]

/-- Uniform star stability, with constants independent of rank and matching size. -/
theorem fixed_center_stability
    (hr : 3 ≤ r) (hs : 2 ≤ s) (hn : 4*(r*(s+1))+s ≤ 4*n) (hupper : n ≤ 2*(r*(s+1)))
    (hcard : S.card = s) (hS : ∀ i ∈ S, ∀ j ∉ S, i < j)
    (hu : ∀ E ∈ F, E.card = r) (hl : LeftClosed F) (hf : ¬ F.HasHypergraphMatching (s+1))
    (ha : dens Sᶜ r F ≤ (1:ℚ)/10^90) :
    F.card ≤ n.choose r - (n-s).choose r := by
  by_contra! hh
  have h : Violation r s S F := ⟨hr,hs,hcard,hn,hupper,hu,hf,hh⟩
  let C := good S F r
  let b := (S \ C).card
  have hC : C ⊆ S := good_subset S F r
  have hc : C.card + b = s := by
    unfold b
    rw [card_sdiff_of_subset hC,hcard]
    have := card_le_card hC
    omega
  have hb : 10^70*(b+1) ≤ s := h.few_bad ha
  have hg : 2 ≤ C.card := by omega
  have hne : C.Nonempty := card_pos.mp (by omega)
  have hstart := h.start hl hS (show C = good S F r from rfl) hne hc hb
  apply hf
  apply hstart.complete C hg hc disjoint_compl_right _ (hl.common hne)
  rw [card_compl,Fintype.card_fin]
  have := card_le_univ C
  rw [Fintype.card_fin] at this
  omega

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset UV FinsetFamily
open Erdos1020.Neon.StarSpectralLean
open OMA.R_Erdos1020_erdos_1020_R2

variable {n r s : ℕ} {S : Finset (Fin n)} {F : Finset (Finset (Fin n))}

private lemma hit_survives (hS : ∀ i ∈ S, ∀ j ∉ S, i < j) {i j : Fin n} (hij : i < j)
    (E : Finset (Fin n)) (hh : ¬ Disjoint S E) :
    ¬ Disjoint S (compress {i} {j} E) := by
  unfold compress
  split
  · obtain ⟨x,hx,hxE⟩ := not_disjoint_iff.mp hh
    apply not_disjoint_iff.mpr
    by_cases he : x = j
    · subst x
      have hi : i ∈ S := by
        by_contra hn
        exact (hS j hx i hn).not_ge hij.le
      exact ⟨i,hi,mem_sdiff.mpr ⟨mem_union_right _ (mem_singleton_self _),
        fun h => hij.ne (mem_singleton.mp h)⟩⟩
    exact ⟨x,hx,mem_sdiff.mpr ⟨mem_union_left _ hxE,fun h => he (mem_singleton.mp h)⟩⟩
  · exact hh

private lemma esc_shift (hS : ∀ i ∈ S, ∀ j ∉ S, i < j) {i j : Fin n} (hij : i < j)
    (F : Finset (Finset (Fin n))) :
    (escEdges (𝓒 {i} {j} F) S).card ≤ (escEdges F S).card := by
  let hit := fun E => ¬ Disjoint S E
  have hsub : 𝓒 {i} {j} (F.filter hit) ⊆ (𝓒 {i} {j} F).filter hit := by
    intro E hE
    rcases mem_compression.mp hE with ⟨he,hc⟩|⟨_,D,hD,rfl⟩
    · obtain ⟨hf,hh⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_compression.mpr (Or.inl ⟨hf,(mem_filter.mp hc).1⟩),hh⟩
    · obtain ⟨hf,hh⟩ := mem_filter.mp hD
      exact mem_filter.mpr ⟨compress_mem_compression hf,hit_survives hS hij _ hh⟩
  have hc := card_le_card hsub
  rw [card_compression] at hc
  have h1 := card_filter_add_card_filter_not (s := F) (Disjoint S)
  have h2 := card_filter_add_card_filter_not (s := 𝓒 {i} {j} F) (Disjoint S)
  rw [card_compression] at h2
  unfold hit at hc
  unfold escEdges
  omega

/-- Refined form of OMA R2's Shifting.exists_shifted_aux. -/
lemma shift_keeping_centers (hS : ∀ i ∈ S, ∀ j ∉ S, i < j)
    (r k : ℕ) (F : Finset (Finset (Fin n))) (hu : ∀ e ∈ F, e.card = r)
    (hf : ¬ F.HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ LeftClosed G ∧
      (escEdges G S).card ≤ (escEdges F S).card := by
  generalize hw : ∑ A ∈ F, ∑ x ∈ A, (x : ℕ) = w
  induction w using Nat.strong_induction_on generalizing F with
  | h w ih =>
    by_cases hs : ∀ i j : Fin n, i < j → 𝓒 {i} {j} F = F
    · refine ⟨F,rfl,hu,hf,?_,le_rfl⟩
      intro T i j hij hi hj h
      have hh := Shifting.shifted_mem F hs (insert j T) h i j hij
        (by simp [hij.ne,hi]) (mem_insert_self _ _)
      have eq : (insert j T ∪ {i}) \ {j} = insert i T := by
        ext x
        by_cases he : x = j
        · subst x
          simp [hij.ne',hj]
        · simp [he]
      rwa [eq] at hh
    push Not at hs
    obtain ⟨i,j,hij,hne⟩ := hs
    have hlt := Shifting.weight_lt i j hij F hne
    have hun : ∀ e ∈ 𝓒 {i} {j} F, e.card = r := by
      have hsz : (F : Set (Finset (Fin n))).Sized r := fun e he => hu e he
      have := hsz.uvCompression (u := {i}) (v := {j}) (by simp)
      exact fun e he => this he
    obtain ⟨G,hc,hg,hn,hl,he⟩ := ih _ (hw ▸ hlt) (𝓒 {i} {j} F) hun
      (Shifting.nomatch_compression i j hij.ne F k hf) rfl
    exact ⟨G,by rwa [card_compression] at hc,hg,hn,hl,he.trans (esc_shift hS hij F)⟩

lemma permute_escapes (S : Finset (Fin n)) (F : Finset (Finset (Fin n))) (s : ℕ)
    (hs : S.card = s) (r k : ℕ) (hu : ∀ E ∈ F, E.card = r) (hf : ¬ F.HasHypergraphMatching k) :
    ∃ C : Finset (Fin n), ∃ G : Finset (Finset (Fin n)), C.card = s ∧
      (∀ i ∈ C, ∀ j ∉ C, i < j) ∧ G.card = F.card ∧
      (∀ E ∈ G, E.card = r) ∧ ¬ G.HasHypergraphMatching k ∧
      (escEdges G C).card = (escEdges F S).card := by
  let C := (univ : Finset (Fin n)).filter (fun x => x.val < s)
  have hc : C.card = s := Shifting.card_lt s (by
    have h := card_le_univ S
    rwa [Fintype.card_fin,hs] at h)
  obtain ⟨σ,hσ⟩ := D_exists_perm S C (hs.trans hc.symm)
  let e := (mapEmbedding σ.toEmbedding).toEmbedding
  refine ⟨C,F.map e,hc, ?_,card_map e,?_,?_,?_⟩
  · intro i hi j hj
    have hj' : s ≤ j.val := le_of_not_gt fun hh => hj (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact show i.val < j.val from lt_of_lt_of_le (mem_filter.mp hi).2 hj'
  · intro E he
    obtain ⟨A,hA,rfl⟩ := mem_map.mp he
    exact (card_map (f := σ.toEmbedding) (s := A)).trans (hu A hA)
  · rintro ⟨M,hM,hMc,hMp⟩
    let B := F.filter fun T => e T ∈ M
    have heq : B.map e = M := by
      ext E
      constructor
      · intro he
        obtain ⟨A,hA,rfl⟩ := mem_map.mp he
        exact (mem_filter.mp hA).2
      · intro he
        obtain ⟨A,hA,rfl⟩ := mem_map.mp (hM he)
        exact mem_map.mpr ⟨A,mem_filter.mpr ⟨hA,he⟩,rfl⟩
    apply hf
    refine ⟨B,filter_subset _ _,by rw [← hMc,← heq,card_map],?_⟩
    intro A hA D hD hne
    exact (disjoint_map σ.toEmbedding).mp
      (hMp (mem_filter.mp hA).2 (mem_filter.mp hD).2 (fun eq => hne (e.injective eq)))
  · unfold escEdges
    rw [filter_map,card_map]
    congr 1
    ext E
    simp only [mem_filter,Function.comp_apply]
    rw [← hσ]
    exact and_congr_right fun _ => disjoint_map σ.toEmbedding

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

theorem uniform_star {n r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s)
    (hn : 4 * (r * (s+1)) + s ≤ 4*n) (hupper : n ≤ 2 * (r * (s+1)))
    (F : Finset (Finset (Fin n))) (hu : ∀ E ∈ F, E.card = r)
    (hf : ¬ F.HasHypergraphMatching (s+1)) (S : Finset (Fin n)) (hS : S.card = s)
    (ha : 10^90 * (F.filter (Disjoint S)).card ≤ (n-s).choose r) :
    F.card ≤ n.choose r - (n-s).choose r := by
  obtain ⟨C,G,hc,hini,hg,hgu,hgf,he⟩ := permute_escapes S F s hS r (s+1) hu hf
  obtain ⟨K,hk,hku,hkf,hkl,hke⟩ := shift_keeping_centers hini r (s+1) G hgu hgf
  rw [← hg,← hk]
  apply fixed_center_stability hr hs hn hupper hc hini hku hkl hkf
  by_contra! hbad
  have hn' : r ≤ n-s := by
    have hr' := Nat.mul_le_mul_right s (by omega : 1 ≤ r)
    rw [Nat.mul_add, Nat.mul_one] at hn
    omega
  have hce : ((Cᶜ).powersetCard r).filter (· ∈ K) = escEdges K C := by
    ext T
    simp only [escEdges, mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨ht,_⟩,hf⟩
      exact ⟨hf,disjoint_compl_right.mono_right ht⟩
    · rintro ⟨hf,hd⟩
      exact ⟨⟨fun i hi => mem_compl.mpr (fun his => disjoint_left.mp hd his hi),hku T hf⟩,hf⟩
  rw [dens_card,card_compl,hce,hc,Fintype.card_fin] at hbad
  have hp : 0 < ((n-s).choose r:ℚ) := by exact_mod_cast Nat.choose_pos hn'
  have h' : 10^90 * (escEdges K C).card ≤ (n-s).choose r :=
    (Nat.mul_le_mul_left (10^90) (hke.trans he.le)).trans ha
  have hQ : (10:ℚ)^90 * (escEdges K C).card ≤ (n-s).choose r := by exact_mod_cast h'
  rw [div_lt_div_iff₀ (by norm_num) hp] at hbad
  linarith only [hQ,hbad]

end Erdos1020.Uniform

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R2_H2_R2.H1 := by
  intro r s n hr hs hn hupper
  exact Erdos1020.Uniform.uniform_star hr hs hn hupper
