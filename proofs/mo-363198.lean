import OMAStatements.S_mo_363198

namespace OMA.X_mo_363198

open OMA.S_mo_363198.QuadColoring
open Finset
open scoped BigOperators

private theorem card_block (n : ℕ) : Fintype.card (Block n) = n.choose 4 := by
  simpa using Fintype.card_finset_len (α := Fin n) 4

private def family {n m : ℕ} (c : Block n → Fin m) (j : Fin m) : Finset (Block n) :=
  univ.filter (fun B => c B = j)

private abbrev Packing {n : ℕ} (F : Finset (Block n)) : Prop :=
  ∀ ⦃B C⦄, B ∈ F → C ∈ F → B ≠ C → (B.val ∩ C.val).card ≤ 1

private theorem packing_family {n m : ℕ} {c : Block n → Fin m} (hc : Good c) (j : Fin m) :
    Packing (family c j) := by
  intro B C hB hC hBC
  have hj : c B = c C := ((mem_filter.mp hB).2).trans (mem_filter.mp hC).2.symm
  exact Nat.le_of_not_gt (fun h => hBC (hc B C hj h))

private def atV {n : ℕ} (F : Finset (Block n)) (v : Fin n) : Finset (Block n) :=
  F.filter (fun B => v ∈ B.val)

private theorem incidence_total {n : ℕ} (F : Finset (Block n)) :
    ∑ v : Fin n, (atV F v).card = 4 * F.card := by
  calc
    _ = ∑ v : Fin n, ∑ B ∈ F, if v ∈ B.val then 1 else 0 := by simp [atV]
    _ = ∑ B ∈ F, ∑ v : Fin n, if v ∈ B.val then 1 else 0 := sum_comm
    _ = ∑ B ∈ F, B.val.card := by simp
    _ = ∑ _B ∈ F, 4 := sum_congr rfl (fun B _ => B.prop)
    _ = _ := by simp [Nat.mul_comm]

private def links {n : ℕ} (F : Finset (Block n)) (v : Fin n) : Finset (Fin n) :=
  (atV F v).biUnion (fun B => B.val.erase v)

private theorem links_subset {n : ℕ} (F : Finset (Block n)) (v : Fin n) :
    links F v ⊆ univ.erase v := by
  intro x hx
  obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
  simp [(mem_erase.mp hxB).1]

private theorem links_card {n : ℕ} (F : Finset (Block n)) (hF : Packing F) (v : Fin n) :
    (links F v).card = 3 * (atV F v).card := by
  have hp : (↑(atV F v) : Set (Block n)).PairwiseDisjoint (fun B => B.val.erase v) := by
    intro B hB C hC hBC
    apply disjoint_left.mpr
    intro x hxB hxC
    have hb := mem_filter.mp hB
    have hc := mem_filter.mp hC
    have hx := mem_erase.mp hxB
    have hy := mem_erase.mp hxC
    have hsub : ({x,v} : Finset (Fin n)) ⊆ B.val ∩ C.val := by
      simp [insert_subset_iff, mem_inter, hx.2, hy.2, hb.2, hc.2]
    have h2 := card_le_card hsub
    simp [hx.1] at h2
    have h1 := hF hb.1 hc.1 hBC
    omega
  unfold links
  rw [card_biUnion hp]
  calc
    _ = ∑ B ∈ atV F v, 3 := by
      apply sum_congr rfl
      intro B hB
      rw [card_erase_of_mem (mem_filter.mp hB).2, B.prop]
    _ = _ := by simp [Nat.mul_comm]

private theorem vertex_bound {n : ℕ} (F : Finset (Block n)) (hF : Packing F) (v : Fin n) :
    (atV F v).card ≤ (n-1)/3 := by
  have h := card_le_card (links_subset F v)
  rw [links_card F hF v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h
  omega

private theorem packing_bound {n : ℕ} (F : Finset (Block n)) (hF : Packing F) :
    F.card ≤ n*((n-1)/3)/4 := by
  have h := sum_le_sum (fun v _ => vertex_bound F hF v)
    (s := (univ : Finset (Fin n)))
  rw [incidence_total] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  change 4 * F.card ≤ n * ((n-1)/3) at h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rwa [mul_comm])

private theorem count_families {n m : ℕ} (c : Block n → Fin m) (b : ℕ)
    (hb : ∀ j, (family c j).card ≤ b) : n.choose 4 ≤ m*b := by
  have hcard : n.choose 4 = ∑ j : Fin m, (family c j).card := by
    rw [← card_block n, ← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [hcard]
  exact (sum_le_sum (fun j _ => hb j)).trans_eq (by simp)

private theorem counting_bound {n m : ℕ} (c : Block n → Fin m) (hc : Good c) :
    n.choose 4 ≤ m*(n*((n-1)/3)/4) :=
  count_families c _ (fun j => packing_bound _ (packing_family hc j))

private theorem second_incidence {n : ℕ} (F : Finset (Block n)) (hF : Packing F) :
    ∑ v : Fin n, ((atV F v).card.choose 2) ≤ F.card.choose 2 := by
  let G (v : Fin n) := (atV F v).powersetCard 2
  have hpair : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint G := by
    intro v _ w _ hvw
    apply disjoint_left.mpr
    intro S hS hT
    obtain ⟨hs,h2⟩ := mem_powersetCard.mp hS
    have ht := (mem_powersetCard.mp hT).1
    obtain ⟨B,C,hBC,rfl⟩ := card_eq_two.mp h2
    have hmB : B ∈ ({B,C} : Finset (Block n)) := by simp
    have hmC : C ∈ ({B,C} : Finset (Block n)) := by simp
    have hBv := mem_filter.mp (hs hmB)
    have hBw := mem_filter.mp (ht hmB)
    have hCv := mem_filter.mp (hs hmC)
    have hCw := mem_filter.mp (ht hmC)
    have hsub : ({v,w} : Finset (Fin n)) ⊆ B.val ∩ C.val := by
      simp [insert_subset_iff, hBv.2, hBw.2, hCv.2, hCw.2]
    have h2 := card_le_card hsub
    simp [hvw] at h2
    have hone := hF hBv.1 hCv.1 hBC
    omega
  have hsub : (univ.biUnion G) ⊆ F.powersetCard 2 := by
    intro S hS
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hS
    obtain ⟨hh,h2⟩ := mem_powersetCard.mp hv
    exact mem_powersetCard.mpr ⟨hh.trans (filter_subset _ _),h2⟩
  have h := card_le_card hsub
  rw [card_biUnion hpair, card_powersetCard] at h
  simpa [G, card_powersetCard] using h

private theorem small_bound {n m : ℕ} (c : Block n → Fin m) (hc : Good c)
    (hn : n = 10 ∨ n = 11) (j : Fin m) :
    (family c j).card ≤ n - 5 := by
  let F := family c j
  have hF : Packing F := packing_family hc j
  have hlin (v : Fin n) : 2 * (atV F v).card ≤ 3 + ((atV F v).card.choose 2) := by
    have hv := vertex_bound F hF v
    have hh : (n - 1) / 3 = 3 := by rcases hn with h | h <;> subst n <;> decide
    rw [hh] at hv
    generalize (atV F v).card = a at hv ⊢
    interval_cases a <;> decide
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => hlin v)
  rw [← mul_sum, incidence_total, sum_add_distrib] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hsecond := second_incidence F hF
  have hb := packing_bound F hF
  change F.card ≤ n-5
  generalize F.card = f at hsum hsecond hb ⊢
  rcases hn with h | h <;> subst n <;> norm_num at hb ⊢ <;>
    interval_cases f <;> norm_num [Nat.choose] at hsecond hsum ⊢ <;> omega

private theorem choose_four (n : ℕ) :
    24 * n.choose 4 = n*(n-1)*(n-2)*(n-3) := by
  change (4 : ℕ).factorial * n.choose 4 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial_succ]
  ring

private theorem residue_bounds {n m : ℕ} (hn : 4 ≤ n) (c : Block n → Fin m) (hc : Good c) :
    (n % 3 = 0 → (n-1)*(n-2) ≤ 2*m) ∧ (n % 3 = 2 → (n-1)*(n-3) ≤ 2*m) := by
  let r := (n-1)/3
  have h := counting_bound c hc
  have hdiv : (n*r/4)*4 ≤ n*r := Nat.div_mul_le_self _ _
  have hglobal : 24 * n.choose 4 ≤ 6*m*n*r := by
    calc
      _ ≤ 24 * (m*(n*r/4)) := Nat.mul_le_mul_left _ h
      _ = (6*m) * ((n*r/4)*4) := by ring
      _ ≤ (6*m) * (n*r) := Nat.mul_le_mul_left _ hdiv
      _ = _ := by ring
  rw [choose_four] at hglobal
  have hr : 0 < r := by dsimp [r]; omega
  have hpos : 0 < 3*n*r := by positivity
  constructor
  · intro hmod
    have hn3 : n-3 = 3*r := by dsimp [r]; omega
    apply (Nat.le_of_mul_le_mul_left (c := 3*n*r) (hc := hpos))
    calc
      _ = n*(n-1)*(n-2)*(n-3) := by rw [hn3]; ring
      _ ≤ 6*m*n*r := hglobal
      _ = _ := by ring
  · intro hmod
    have hn2 : n-2 = 3*r := by dsimp [r]; omega
    apply (Nat.le_of_mul_le_mul_left (c := 3*n*r) (hc := hpos))
    calc
      _ = n*(n-1)*(n-2)*(n-3) := by rw [hn2]; ring
      _ ≤ 6*m*n*r := hglobal
      _ = _ := by ring

private abbrev Through {n : ℕ} (T : Pair n) := {B : Block n // T.val ⊆ B.val}

private def throughEquiv {n : ℕ} (T : Pair n) :
    Through T ≃ (Finset.univ \ T.val).powersetCard 2 where
  toFun B := ⟨B.val.val \ T.val, mem_powersetCard.mpr
    ⟨sdiff_subset_sdiff_left T.val (subset_univ _), by
      rw [card_sdiff_of_subset B.prop, B.val.prop, T.prop]⟩⟩
  invFun S :=
    ⟨⟨T.val ∪ S.val, by
      have hS := mem_powersetCard.mp S.prop
      have hd : Disjoint T.val S.val := by
        apply disjoint_left.mpr
        intro i hiT hiS
        exact (mem_sdiff.mp (hS.1 hiS)).2 hiT
      rw [card_union_of_disjoint hd, T.prop, hS.2]⟩, subset_union_left⟩
  left_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    exact union_sdiff_of_subset B.prop
  right_inv S := by
    apply Subtype.ext
    have hS := (mem_powersetCard.mp S.prop).1
    ext i
    by_cases hi : i ∈ S.val
    · simp [hi, (mem_sdiff.mp (hS hi)).2]
    · simp [hi]

private theorem through_card {n : ℕ} (T : Pair n) :
    Fintype.card (Through T) = (n-2).choose 2 := by
  rw [Fintype.card_congr (throughEquiv T), Fintype.card_coe, card_powersetCard,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, T.prop]

private theorem through_injective {n m : ℕ} {c : Block n → Fin m}
    (hc : Good c) (T : Pair n) : Function.Injective (fun B : Through T => c B.val) := by
  intro A B h
  apply Subtype.ext
  apply hc _ _ h
  calc
    2 = T.val.card := T.prop.symm
    _ ≤ (A.val.val ∩ B.val.val).card := card_le_card (subset_inter A.prop B.prop)

private theorem clique_bound {n m : ℕ} (hn : 4 ≤ n) (c : Block n → Fin m) (hc : Good c) :
    (n-2).choose 2 ≤ m := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => by cases congrArg Fin.val h
  let T : Pair n := ⟨{i,j}, by simp [hij]⟩
  have h := Fintype.card_le_of_injective _ (through_injective hc T)
  simpa [through_card] using h

private theorem large_good {n m : ℕ} {c : Block n → Fin m} (hc : Large c) : Good c := by
  intro A B hAB hcard
  obtain ⟨S,hS,hcardS⟩ := exists_subset_card_eq hcard
  let T : Pair n := ⟨S,hcardS⟩
  obtain ⟨C,hC,huniq⟩ := hc (c B) T
  have hA : A = C := huniq A ⟨hAB, hS.trans inter_subset_left⟩
  have hB : B = C := huniq B ⟨rfl, hS.trans inter_subset_right⟩
  exact hA.trans hB.symm

private theorem good_large {n : ℕ} {c : Block n → Fin ((n-2).choose 2)} (hc : Good c) : Large c := by
  intro j T
  let f : Through T → Fin ((n-2).choose 2) := fun B => c B.val
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨through_injective hc T, by simp [through_card]⟩
  obtain ⟨B,hB⟩ := hb.surjective j
  refine ⟨B.val, ⟨hB,B.prop⟩, ?_⟩
  intro A hA
  exact congrArg Subtype.val (hb.injective (show f ⟨A,hA.2⟩ = f B from hA.1.trans hB.symm))

private theorem large_links {n m : ℕ} {c : Block n → Fin m} (hc : Large c)
    (j : Fin m) (v : Fin n) : links (family c j) v = univ.erase v := by
  refine Subset.antisymm (links_subset _ _) ?_
  intro x hx
  have hvx := (mem_erase.mp hx).1
  let T : Pair n := ⟨{x,v}, by simp [hvx]⟩
  obtain ⟨B,⟨hB,hT⟩,_⟩ := hc j T
  have hxB : x ∈ B.val := hT (by simp [T])
  have hvB : v ∈ B.val := hT (by simp [T])
  exact mem_biUnion.mpr ⟨B, by simp [atV, family, hB, hvB], by simp [hxB, hvx]⟩

private theorem large_residue {n : ℕ} (hn : 4 ≤ n)
    {c : Block n → Fin ((n-2).choose 2)} (hc : Large c) : n%12=1 ∨ n%12=4 := by
  let j : Fin ((n-2).choose 2) := ⟨0, Nat.choose_pos (by omega)⟩
  let F := family c j
  let r := (n-1)/3
  have hdeg (v : Fin n) : 3 * (atV F v).card = n-1 := by
    rw [← links_card F (packing_family (large_good hc) j) v, show F = family c j from rfl,
      large_links hc j v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hr (v : Fin n) : (atV F v).card = r := by
    have h := hdeg v
    dsimp [r]
    omega
  have hn3 : n = 3*r+1 := by
    let v : Fin n := ⟨0, by omega⟩
    have h := hdeg v
    rw [hr v] at h
    omega
  have hb := incidence_total F
  simp_rw [hr] at hb
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  change n * r = 4 * F.card at hb
  have hmod : (n % 4 * (r % 4)) % 4 = 0 := by
    rw [← Nat.mul_mod, hb]
    simp
  have hn4 : n % 4 = (3 * (r % 4) + 1) % 4 := by omega
  have hn12 : n % 12 = 3 * (r % 4) + 1 := by omega
  rw [hn4] at hmod
  have hr4 : r % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : r % 4
  · left
    omega
  · right
    omega
  · norm_num [h] at hmod
  · norm_num [h] at hmod

private theorem restrict_feasible {n N m : ℕ} (h : n ≤ N) (hc : Feasible N m) : Feasible n m := by
  obtain ⟨c,hc⟩ := hc
  let e := Fin.castLEEmb h
  let lift (B : Block n) : Block N := ⟨B.val.map e, by rw [card_map, B.prop]⟩
  refine ⟨c ∘ lift, ?_⟩
  intro A B hAB hsize
  have he := hc (lift A) (lift B) hAB (by
    change 2 ≤ ((A.val.map e) ∩ (B.val.map e)).card
    rwa [← map_inter, card_map])
  exact Subtype.ext (map_injective e (congrArg Subtype.val he))

private theorem choose_minimum {n bound : ℕ} (h : Feasible n bound) :
    ∃ m, Minimum n m ∧ m ≤ bound := by
  classical
  have he : ∃ m, Feasible n m := ⟨bound,h⟩
  exact ⟨Nat.find he, ⟨Nat.find_spec he, fun m hm => Nat.find_min' he hm⟩, Nat.find_min' he h⟩

private theorem min_from_large {n : ℕ} (hn : 4≤n) (h : LargeAt n) :
    Minimum n ((n-2).choose 2) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨⟨c,large_good hc⟩, fun m ⟨f,hf⟩ => clique_bound hn f hf⟩

private theorem choose_two_twice (n : ℕ) : 2 * n.choose 2 = n*(n-1) := by
  change (2 : ℕ).factorial * n.choose 2 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial_succ, mul_comm]

private theorem min_from_successor {n : ℕ} (hn : 4≤n) (h3 : n%3=0) (h : LargeAt (n+1)) :
    Minimum n ((n-1).choose 2) := by
  obtain ⟨c,hc⟩ := h
  have hf : Feasible (n+1) ((n+1-2).choose 2) := ⟨c,large_good hc⟩
  have he : n+1-2=n-1 := by omega
  rw [he] at hf
  refine ⟨restrict_feasible (by omega) hf, ?_⟩
  rintro m ⟨c,hc⟩
  have h := (residue_bounds hn c hc).1 h3
  have he := choose_two_twice (n-1)
  have hsub : n-1-1=n-2 := by omega
  rw [hsub] at he
  omega

private theorem cofinal_admissible (n : ℕ) :
    ∃ N, n ≤ N ∧ N ≤ n+8 ∧ (N%12=1 ∨ N%12=4) := by
  let r := n % 12
  have hr : r = n % 12 := rfl
  have hb : r < 12 := Nat.mod_lt _ (by decide)
  interval_cases r
  · exact ⟨n+1, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n, le_rfl, by omega, Or.inl (by omega)⟩
  · exact ⟨n+2, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨n+1, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨n, le_rfl, by omega, Or.inr (by omega)⟩
  · exact ⟨n+8, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n+7, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n+6, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n+5, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n+4, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n+3, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n+2, by omega, by omega, Or.inl (by omega)⟩

private theorem large_consequences {N₀ : ℕ}
    (h : ∀ N, N₀≤N → (N%12=1 ∨ N%12=4) → LargeAt N)
    (n : ℕ) (hn : 4≤n) (h₀ : N₀≤n) :
    (∃ m, Minimum n m ∧ (n-2).choose 2 ≤ m ∧ m ≤ (n+6).choose 2) ∧
      ((n%12=1 ∨ n%12=4) → Minimum n ((n-2).choose 2)) ∧
      ((n%12=0 ∨ n%12=3) → Minimum n ((n-1).choose 2)) := by
  refine ⟨?_,fun hmod => min_from_large hn (h n h₀ hmod),?_⟩
  · obtain ⟨N,hnN,hN,hmod⟩ := cofinal_admissible n
    obtain ⟨c,hc⟩ := h N (h₀.trans hnN) hmod
    obtain ⟨m,hm,hmN⟩ := choose_minimum (restrict_feasible hnN ⟨c,large_good hc⟩)
    obtain ⟨f,hf⟩ := hm.1
    have hchoose : (N-2).choose 2 ≤ (n+6).choose 2 := Nat.choose_le_choose _ (by omega)
    exact ⟨m,hm,clique_bound hn f hf,hmN.trans hchoose⟩
  · intro hmod
    apply min_from_successor hn (by omega)
    apply h (n+1) (by omega)
    rcases hmod with hm | hm
    · left
      omega
    · right
      omega

private theorem fifteen_sixteen (h : LargeAt 16) : Minimum 15 91 ∧ Minimum 16 91 :=
  ⟨min_from_successor (n := 15) (by decide) (by decide) h,
    min_from_large (n := 16) (by decide) h⟩

private def packingRel {n : ℕ} (a b : Finset (Fin n)) : Prop := (a∩b).card ≤ 1

private instance {n : ℕ} (a b : Finset (Fin n)) : Decidable (packingRel a b) :=
  inferInstanceAs (Decidable ((a∩b).card ≤ 1))

private instance {n : ℕ} : Std.Symm (packingRel (n := n)) :=
  ⟨fun _ _ h => by simpa only [packingRel, inter_comm] using h⟩

private def bitCode {n : ℕ} (b : Finset (Fin n)) : ℕ :=
  ∑ x ∈ b, 2^x.val

private def freshBits (used : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => !(used.testBit b) && freshBits (used ||| (1 <<< b)) bs

private theorem freshBits_spec (used : ℕ) (l : List ℕ) (h : freshBits used l = true) :
    l.Nodup ∧ ∀ b ∈ l, used.testBit b = false := by
  induction l generalizing used with
  | nil => simp
  | cons b bs ih =>
    change (!(used.testBit b) && freshBits (used ||| (1 <<< b)) bs) = true at h
    obtain ⟨hb,hbs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hnodup,htail⟩ := ih _ hbs
    refine ⟨List.nodup_cons.mpr ⟨?_,hnodup⟩,?_⟩
    · intro hb'
      have ht := htail b hb'
      rw [Nat.testBit_or, Nat.testBit_shiftLeft] at ht
      simp at ht
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · cases he : used.testBit x <;> simp_all
      · exact (Bool.or_eq_false_iff.mp (by simpa only [Nat.testBit_or] using htail x hx)).1

private def checkCert {n : ℕ} (F : List (List (Finset (Fin n)))) : Prop :=
  freshBits 0 (F.flatten.map bitCode) = true ∧ F.flatten.length = n.choose 4 ∧
    F.flatten.all (fun B => B.card == 4) = true ∧
    F.all (fun r => decide (r.Pairwise packingRel)) = true

private instance {n : ℕ} (F : List (List (Finset (Fin n)))) : Decidable (checkCert F) := by
  unfold checkCert
  infer_instance

private theorem feasible_certificate {n : ℕ} (F : List (List (Finset (Fin n))))
    (hF : checkCert F) : Feasible n F.length := by
  classical
  obtain ⟨hnodup,hlen,hsize,hpack⟩ := hF
  have hcodes := (freshBits_spec _ _ hnodup).1
  have hsub : F.flatten.toFinset ⊆ (univ : Finset (Fin n)).powersetCard 4 := by
    intro B hB
    have hh := List.all_eq_true.mp hsize B (List.mem_toFinset.mp hB)
    exact mem_powersetCard.mpr ⟨subset_univ _,beq_iff_eq.mp hh⟩
  have he : F.flatten.toFinset = (univ : Finset (Fin n)).powersetCard 4 := by
    apply eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ hcodes), hlen, card_powersetCard,
      card_univ, Fintype.card_fin]
  have hfind (B : Block n) : ∃ j : Fin F.length, B.val ∈ F.get j := by
    have hB : B.val ∈ F.flatten := by
      apply List.mem_toFinset.mp
      rw [he]
      exact mem_powersetCard.mpr ⟨subset_univ _,B.prop⟩
    obtain ⟨r,hr,hrB⟩ := List.mem_flatten.mp hB
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
    exact ⟨j,hj.symm ▸ hrB⟩
  choose c hc using hfind
  refine ⟨c,?_⟩
  intro A B hab hsize
  by_contra hn
  have hp : (F.get (c A)).Pairwise packingRel :=
    of_decide_eq_true (List.all_eq_true.mp hpack _ (List.get_mem ..))
  have hle := hp.forall (hc A) (hab ▸ hc B) (fun hv => hn (Subtype.ext hv))
  unfold packingRel at hle
  omega
private def cert10 : List (List (Finset (Fin 10))) := [
  [{0,1,2,3}, {3,5,8,9}, {2,6,7,9}, {0,4,6,8}, {1,4,5,7}],
  [{1,2,3,4}, {4,6,8,9}, {0,3,7,9}, {0,1,5,8}, {2,5,6,7}],
  [{2,3,4,5}, {0,5,8,9}, {1,4,7,9}, {1,2,6,8}, {0,3,6,7}],
  [{3,4,5,6}, {1,6,8,9}, {2,5,7,9}, {0,2,3,8}, {0,1,4,7}],
  [{0,4,5,6}, {0,2,8,9}, {3,6,7,9}, {1,3,4,8}, {1,2,5,7}],
  [{0,1,5,6}, {1,3,8,9}, {0,4,7,9}, {2,4,5,8}, {2,3,6,7}],
  [{0,1,2,6}, {2,4,8,9}, {1,5,7,9}, {3,5,6,8}, {0,3,4,7}],
  [{0,2,7,9}, {0,1,3,6}, {1,4,8,9}, {3,5,7,8}, {2,4,5,6}],
  [{1,3,7,9}, {0,1,2,4}, {2,5,8,9}, {4,6,7,8}, {0,3,5,6}],
  [{2,4,7,9}, {1,2,3,5}, {3,6,8,9}, {0,5,7,8}, {0,1,4,6}],
  [{3,5,7,9}, {2,3,4,6}, {0,4,8,9}, {1,6,7,8}, {0,1,2,5}],
  [{4,6,7,9}, {0,3,4,5}, {1,5,8,9}, {0,2,7,8}, {1,2,3,6}],
  [{0,5,7,9}, {1,4,5,6}, {2,6,8,9}, {1,3,7,8}, {0,2,3,4}],
  [{1,6,7,9}, {0,2,5,6}, {0,3,8,9}, {2,4,7,8}, {1,3,4,5}],
  [{2,3,7,8}, {4,5,6,7}, {0,1,4,8}, {0,2,6,9}, {1,3,5,9}],
  [{3,4,7,8}, {0,5,6,7}, {1,2,5,8}, {0,1,3,9}, {2,4,6,9}],
  [{4,5,7,8}, {0,1,6,7}, {2,3,6,8}, {1,2,4,9}, {0,3,5,9}],
  [{5,6,7,8}, {0,1,2,7}, {0,3,4,8}, {2,3,5,9}, {1,4,6,9}],
  [{0,6,7,8}, {1,2,3,7}, {1,4,5,8}, {3,4,6,9}, {0,2,5,9}],
  [{0,1,7,8}, {2,3,4,7}, {2,5,6,8}, {0,4,5,9}, {1,3,6,9}],
  [{1,2,7,8}, {3,4,5,7}, {0,3,6,8}, {1,5,6,9}, {0,2,4,9}],
  [{0,2,3,9}, {0,5,6,8}, {1,2,4,5}, {1,3,6,7}, {4,7,8,9}],
  [{1,3,4,9}, {0,1,6,8}, {2,3,5,6}, {0,2,4,7}, {5,7,8,9}],
  [{2,4,5,9}, {0,1,2,8}, {0,3,4,6}, {1,3,5,7}, {6,7,8,9}],
  [{3,5,6,9}, {1,2,3,8}, {0,1,4,5}, {2,4,6,7}, {0,7,8,9}],
  [{0,4,6,9}, {2,3,4,8}, {1,2,5,6}, {0,3,5,7}, {1,7,8,9}],
  [{0,1,5,9}, {3,4,5,8}, {0,2,3,6}, {1,4,6,7}, {2,7,8,9}],
  [{1,2,6,9}, {4,5,6,8}, {0,1,3,4}, {0,2,5,7}, {3,7,8,9}],
  [{0,2,4,5}, {1,4,7,8}, {3,5,6,7}, {0,6,8,9}, {1,2,3,9}],
  [{1,3,5,6}, {2,5,7,8}, {0,4,6,7}, {0,1,8,9}, {2,3,4,9}],
  [{0,2,4,6}, {3,6,7,8}, {0,1,5,7}, {1,2,8,9}, {3,4,5,9}],
  [{0,1,3,5}, {0,4,7,8}, {1,2,6,7}, {2,3,8,9}, {4,5,6,9}],
  [{1,2,4,6}, {1,5,7,8}, {0,2,3,7}, {3,4,8,9}, {0,5,6,9}],
  [{0,2,3,5}, {2,6,7,8}, {1,3,4,7}, {4,5,8,9}, {0,1,6,9}],
  [{1,3,4,6}, {0,3,7,8}, {2,4,5,7}, {5,6,8,9}, {0,1,2,9}],
  [{4,5,7,9}, {0,2,4,8}, {1,5,6,8}, {2,3,6,9}, {0,1,3,7}],
  [{5,6,7,9}, {1,3,5,8}, {0,2,6,8}, {0,3,4,9}, {1,2,4,7}],
  [{0,6,7,9}, {2,4,6,8}, {0,1,3,8}, {1,4,5,9}, {2,3,5,7}],
  [{0,1,7,9}, {0,3,5,8}, {1,2,4,8}, {2,5,6,9}, {3,4,6,7}],
  [{1,2,7,9}, {1,4,6,8}, {2,3,5,8}, {0,3,6,9}, {0,4,5,7}],
  [{2,3,7,9}, {0,2,5,8}, {3,4,6,8}, {0,1,4,9}, {1,5,6,7}],
  [{3,4,7,9}, {1,3,6,8}, {0,4,5,8}, {1,2,5,9}, {0,2,6,7}]
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem feasible10 : Feasible 10 42 :=
  feasible_certificate cert10 (by decide)

private def cert13 : List (List (Finset (Fin 13))) := [
  [{0,1,3,9}, {1,2,4,10}, {2,3,5,11}, {3,4,6,12}, {0,4,5,7}, {1,5,6,8}, {2,6,7,9}, {3,7,8,10}, {4,8,9,11}, {5,9,10,12}, {0,6,10,11}, {1,7,11,12}, {0,2,8,12}],
  [{0,2,5,6}, {1,3,6,7}, {2,4,7,8}, {3,5,8,9}, {4,6,9,10}, {5,7,10,11}, {6,8,11,12}, {0,7,9,12}, {0,1,8,10}, {1,2,9,11}, {2,3,10,12}, {0,3,4,11}, {1,4,5,12}],
  [{0,4,10,12}, {0,1,5,11}, {1,2,6,12}, {0,2,3,7}, {1,3,4,8}, {2,4,5,9}, {3,5,6,10}, {4,6,7,11}, {5,7,8,12}, {0,6,8,9}, {1,7,9,10}, {2,8,10,11}, {3,9,11,12}],
  [{0,6,7,11}, {2,3,10,11}, {6,8,10,12}, {1,2,6,9}, {0,2,4,8}, {5,8,9,11}, {4,7,9,10}, {3,4,5,6}, {2,5,7,12}, {1,3,7,8}, {0,3,9,12}, {1,4,11,12}, {0,1,5,10}],
  [{1,7,8,12}, {3,4,11,12}, {0,7,9,11}, {2,3,7,10}, {1,3,5,9}, {6,9,10,12}, {5,8,10,11}, {4,5,6,7}, {0,3,6,8}, {2,4,8,9}, {0,1,4,10}, {0,2,5,12}, {1,2,6,11}],
  [{0,2,8,9}, {0,4,5,12}, {1,8,10,12}, {3,4,8,11}, {2,4,6,10}, {0,7,10,11}, {6,9,11,12}, {5,6,7,8}, {1,4,7,9}, {3,5,9,10}, {1,2,5,11}, {0,1,3,6}, {2,3,7,12}],
  [{1,3,9,10}, {0,1,5,6}, {0,2,9,11}, {4,5,9,12}, {3,5,7,11}, {1,8,11,12}, {0,7,10,12}, {6,7,8,9}, {2,5,8,10}, {4,6,10,11}, {2,3,6,12}, {1,2,4,7}, {0,3,4,8}],
  [{2,4,10,11}, {1,2,6,7}, {1,3,10,12}, {0,5,6,10}, {4,6,8,12}, {0,2,9,12}, {0,1,8,11}, {7,8,9,10}, {3,6,9,11}, {5,7,11,12}, {0,3,4,7}, {2,3,5,8}, {1,4,5,9}],
  [{3,5,11,12}, {2,3,7,8}, {0,2,4,11}, {1,6,7,11}, {0,5,7,9}, {0,1,3,10}, {1,2,9,12}, {8,9,10,11}, {4,7,10,12}, {0,6,8,12}, {1,4,5,8}, {3,4,6,9}, {2,5,6,10}],
  [{0,4,6,12}, {3,4,8,9}, {1,3,5,12}, {2,7,8,12}, {1,6,8,10}, {1,2,4,11}, {0,2,3,10}, {9,10,11,12}, {0,5,8,11}, {0,1,7,9}, {2,5,6,9}, {4,5,7,10}, {3,6,7,11}],
  [{0,1,5,7}, {4,5,9,10}, {0,2,4,6}, {0,3,8,9}, {2,7,9,11}, {2,3,5,12}, {1,3,4,11}, {0,10,11,12}, {1,6,9,12}, {1,2,8,10}, {3,6,7,10}, {5,6,8,11}, {4,7,8,12}],
  [{1,2,6,8}, {5,6,10,11}, {1,3,5,7}, {1,4,9,10}, {3,8,10,12}, {0,3,4,6}, {2,4,5,12}, {0,1,11,12}, {0,2,7,10}, {2,3,9,11}, {4,7,8,11}, {6,7,9,12}, {0,5,8,9}],
  [{2,3,7,9}, {6,7,11,12}, {2,4,6,8}, {2,5,10,11}, {0,4,9,11}, {1,4,5,7}, {0,3,5,6}, {0,1,2,12}, {1,3,8,11}, {3,4,10,12}, {5,8,9,12}, {0,7,8,10}, {1,6,9,10}],
  [{3,4,8,10}, {0,7,8,12}, {3,5,7,9}, {3,6,11,12}, {1,5,10,12}, {2,5,6,8}, {1,4,6,7}, {0,1,2,3}, {2,4,9,12}, {0,4,5,11}, {0,6,9,10}, {1,8,9,11}, {2,7,10,11}],
  [{4,5,9,11}, {0,1,8,9}, {4,6,8,10}, {0,4,7,12}, {0,2,6,11}, {3,6,7,9}, {2,5,7,8}, {1,2,3,4}, {0,3,5,10}, {1,5,6,12}, {1,7,10,11}, {2,9,10,12}, {3,8,11,12}],
  [{5,6,10,12}, {1,2,9,10}, {5,7,9,11}, {0,1,5,8}, {1,3,7,12}, {4,7,8,10}, {3,6,8,9}, {2,3,4,5}, {1,4,6,11}, {0,2,6,7}, {2,8,11,12}, {0,3,10,11}, {0,4,9,12}],
  [{3,4,7,9}, {1,2,7,10}, {4,6,10,12}, {2,4,5,11}, {2,8,9,12}, {0,5,7,12}, {3,5,8,10}, {0,1,4,8}, {0,2,3,6}, {1,3,11,12}, {1,5,6,9}, {6,7,8,11}, {0,9,10,11}],
  [{4,5,8,10}, {2,3,8,11}, {0,5,7,11}, {3,5,6,12}, {0,3,9,10}, {0,1,6,8}, {4,6,9,11}, {1,2,5,9}, {1,3,4,7}, {0,2,4,12}, {2,6,7,10}, {7,8,9,12}, {1,10,11,12}],
  [{5,6,9,11}, {3,4,9,12}, {1,6,8,12}, {0,4,6,7}, {1,4,10,11}, {1,2,7,9}, {5,7,10,12}, {2,3,6,10}, {2,4,5,8}, {0,1,3,5}, {3,7,8,11}, {0,8,9,10}, {0,2,11,12}],
  [{6,7,10,12}, {0,4,5,10}, {0,2,7,9}, {1,5,7,8}, {2,5,11,12}, {2,3,8,10}, {0,6,8,11}, {3,4,7,11}, {3,5,6,9}, {1,2,4,6}, {4,8,9,12}, {1,9,10,11}, {0,1,3,12}],
  [{0,7,8,11}, {1,5,6,11}, {1,3,8,10}, {2,6,8,9}, {0,3,6,12}, {3,4,9,11}, {1,7,9,12}, {4,5,8,12}, {4,6,7,10}, {2,3,5,7}, {0,5,9,10}, {2,10,11,12}, {0,1,2,4}],
  [{1,8,9,12}, {2,6,7,12}, {2,4,9,11}, {3,7,9,10}, {0,1,4,7}, {4,5,10,12}, {0,2,8,10}, {0,5,6,9}, {5,7,8,11}, {3,4,6,8}, {1,6,10,11}, {0,3,11,12}, {1,2,3,5}],
  [{0,2,9,10}, {0,3,7,8}, {3,5,10,12}, {4,8,10,11}, {1,2,5,8}, {0,5,6,11}, {1,3,9,11}, {1,6,7,10}, {6,8,9,12}, {4,5,7,9}, {2,7,11,12}, {0,1,4,12}, {2,3,4,6}],
  [{1,3,10,11}, {1,4,8,9}, {0,4,6,11}, {5,9,11,12}, {2,3,6,9}, {1,6,7,12}, {2,4,10,12}, {2,7,8,11}, {0,7,9,10}, {5,6,8,10}, {0,3,8,12}, {0,1,2,5}, {3,4,5,7}],
  [{2,4,11,12}, {2,5,9,10}, {1,5,7,12}, {0,6,10,12}, {3,4,7,10}, {0,2,7,8}, {0,3,5,11}, {3,8,9,12}, {1,8,10,11}, {6,7,9,11}, {0,1,4,9}, {1,2,3,6}, {4,5,6,8}],
  [{0,3,5,12}, {3,6,10,11}, {0,2,6,8}, {0,1,7,11}, {4,5,8,11}, {1,3,8,9}, {1,4,6,12}, {0,4,9,10}, {2,9,11,12}, {7,8,10,12}, {1,2,5,10}, {2,3,4,7}, {5,6,7,9}],
  [{0,1,4,6}, {4,7,11,12}, {1,3,7,9}, {1,2,8,12}, {5,6,9,12}, {2,4,9,10}, {0,2,5,7}, {1,5,10,11}, {0,3,10,12}, {0,8,9,11}, {2,3,6,11}, {3,4,5,8}, {6,7,8,10}],
  [{1,2,5,7}, {0,5,8,12}, {2,4,8,10}, {0,2,3,9}, {0,6,7,10}, {3,5,10,11}, {1,3,6,8}, {2,6,11,12}, {0,1,4,11}, {1,9,10,12}, {3,4,7,12}, {4,5,6,9}, {7,8,9,11}],
  [{2,3,6,8}, {0,1,6,9}, {3,5,9,11}, {1,3,4,10}, {1,7,8,11}, {4,6,11,12}, {2,4,7,9}, {0,3,7,12}, {1,2,5,12}, {0,2,10,11}, {0,4,5,8}, {5,6,7,10}, {8,9,10,12}],
  [{6,7,10,11}, {1,2,7,8}, {0,1,10,12}, {2,4,5,10}, {0,2,3,11}, {0,4,7,9}, {1,3,4,6}, {3,8,9,10}, {2,6,9,12}, {0,5,6,8}, {4,8,11,12}, {3,5,7,12}, {1,5,9,11}],
  [{7,8,11,12}, {2,3,8,9}, {0,1,2,11}, {3,5,6,11}, {1,3,4,12}, {1,5,8,10}, {2,4,5,7}, {4,9,10,11}, {0,3,7,10}, {1,6,7,9}, {0,5,9,12}, {0,4,6,8}, {2,6,10,12}],
  [{0,8,9,12}, {3,4,9,10}, {1,2,3,12}, {4,6,7,12}, {0,2,4,5}, {2,6,9,11}, {3,5,6,8}, {5,10,11,12}, {1,4,8,11}, {2,7,8,10}, {0,1,6,10}, {1,5,7,9}, {0,3,7,11}],
  [{0,1,9,10}, {4,5,10,11}, {0,2,3,4}, {0,5,7,8}, {1,3,5,6}, {3,7,10,12}, {4,6,7,9}, {0,6,11,12}, {2,5,9,12}, {3,8,9,11}, {1,2,7,11}, {2,6,8,10}, {1,4,8,12}],
  [{1,2,10,11}, {5,6,11,12}, {1,3,4,5}, {1,6,8,9}, {2,4,6,7}, {0,4,8,11}, {5,7,8,10}, {0,1,7,12}, {0,3,6,10}, {4,9,10,12}, {2,3,8,12}, {3,7,9,11}, {0,2,5,9}],
  [{2,3,11,12}, {0,6,7,12}, {2,4,5,6}, {2,7,9,10}, {3,5,7,8}, {1,5,9,12}, {6,8,9,11}, {0,1,2,8}, {1,4,7,11}, {0,5,10,11}, {0,3,4,9}, {4,8,10,12}, {1,3,6,10}],
  [{0,3,4,12}, {0,1,7,8}, {3,5,6,7}, {3,8,10,11}, {4,6,8,9}, {0,2,6,10}, {7,9,10,12}, {1,2,3,9}, {2,5,8,12}, {1,6,11,12}, {1,4,5,10}, {0,5,9,11}, {2,4,7,11}],
  [{0,1,4,5}, {1,2,8,9}, {4,6,7,8}, {4,9,11,12}, {5,7,9,10}, {1,3,7,11}, {0,8,10,11}, {2,3,4,10}, {0,3,6,9}, {0,2,7,12}, {2,5,6,11}, {1,6,10,12}, {3,5,8,12}],
  [{1,2,5,6}, {2,3,9,10}, {5,7,8,9}, {0,5,10,12}, {6,8,10,11}, {2,4,8,12}, {1,9,11,12}, {3,4,5,11}, {1,4,7,10}, {0,1,3,8}, {3,6,7,12}, {0,2,7,11}, {0,4,6,9}],
  [{2,3,6,7}, {3,4,10,11}, {6,8,9,10}, {0,1,6,11}, {7,9,11,12}, {0,3,5,9}, {0,2,10,12}, {4,5,6,12}, {2,5,8,11}, {1,2,4,9}, {0,4,7,8}, {1,3,8,12}, {1,5,7,10}],
  [{3,4,7,8}, {4,5,11,12}, {7,9,10,11}, {1,2,7,12}, {0,8,10,12}, {1,4,6,10}, {0,1,3,11}, {0,5,6,7}, {3,6,9,12}, {2,3,5,10}, {1,5,8,9}, {0,2,4,9}, {2,6,8,11}],
  [{4,5,8,9}, {0,5,6,12}, {8,10,11,12}, {0,2,3,8}, {0,1,9,11}, {2,5,7,11}, {1,2,4,12}, {1,6,7,8}, {0,4,7,10}, {3,4,6,11}, {2,6,9,10}, {1,3,5,10}, {3,7,9,12}],
  [{5,6,9,10}, {0,1,6,7}, {0,9,11,12}, {1,3,4,9}, {1,2,10,12}, {3,6,8,12}, {0,2,3,5}, {2,7,8,9}, {1,5,8,11}, {4,5,7,12}, {3,7,10,11}, {2,4,6,11}, {0,4,8,10}],
  [{2,3,7,11}, {1,2,4,5}, {1,3,9,12}, {0,3,5,8}, {5,6,7,12}, {2,8,10,12}, {1,6,8,11}, {3,4,6,10}, {5,9,10,11}, {0,4,11,12}, {4,7,8,9}, {0,2,6,9}, {0,1,7,10}],
  [{3,4,8,12}, {2,3,5,6}, {0,2,4,10}, {1,4,6,9}, {0,6,7,8}, {0,3,9,11}, {2,7,9,12}, {4,5,7,11}, {6,10,11,12}, {0,1,5,12}, {5,8,9,10}, {1,3,7,10}, {1,2,8,11}],
  [{0,4,5,9}, {3,4,6,7}, {1,3,5,11}, {2,5,7,10}, {1,7,8,9}, {1,4,10,12}, {0,3,8,10}, {5,6,8,12}, {0,7,11,12}, {0,1,2,6}, {6,9,10,11}, {2,4,8,11}, {2,3,9,12}],
  [{1,5,6,10}, {4,5,7,8}, {2,4,6,12}, {3,6,8,11}, {2,8,9,10}, {0,2,5,11}, {1,4,9,11}, {0,6,7,9}, {0,1,8,12}, {1,2,3,7}, {7,10,11,12}, {3,5,9,12}, {0,3,4,10}],
  [{2,6,7,11}, {5,6,8,9}, {0,3,5,7}, {4,7,9,12}, {3,9,10,11}, {1,3,6,12}, {2,5,10,12}, {1,7,8,10}, {0,1,2,9}, {2,3,4,8}, {0,8,11,12}, {0,4,6,10}, {1,4,5,11}],
  [{3,7,8,12}, {6,7,9,10}, {1,4,6,8}, {0,5,8,10}, {4,10,11,12}, {0,2,4,7}, {0,3,6,11}, {2,8,9,11}, {1,2,3,10}, {3,4,5,9}, {0,1,9,12}, {1,5,7,11}, {2,5,6,12}],
  [{0,4,8,9}, {7,8,10,11}, {2,5,7,9}, {1,6,9,11}, {0,5,11,12}, {1,3,5,8}, {1,4,7,12}, {3,9,10,12}, {2,3,4,11}, {4,5,6,10}, {0,1,2,10}, {2,6,8,12}, {0,3,6,7}],
  [{1,5,9,10}, {8,9,11,12}, {3,6,8,10}, {2,7,10,12}, {0,1,6,12}, {2,4,6,9}, {0,2,5,8}, {0,4,10,11}, {3,4,5,12}, {5,6,7,11}, {1,2,3,11}, {0,3,7,9}, {1,4,7,8}],
  [{2,6,10,11}, {0,9,10,12}, {4,7,9,11}, {0,3,8,11}, {0,1,2,7}, {3,5,7,10}, {1,3,6,9}, {1,5,11,12}, {0,4,5,6}, {6,7,8,12}, {2,3,4,12}, {1,4,8,10}, {2,5,8,9}],
  [{3,7,11,12}, {0,1,10,11}, {5,8,10,12}, {1,4,9,12}, {1,2,3,8}, {4,6,8,11}, {2,4,7,10}, {0,2,6,12}, {1,5,6,7}, {0,7,8,9}, {0,3,4,5}, {2,5,9,11}, {3,6,9,10}],
  [{0,4,8,12}, {1,2,11,12}, {0,6,9,11}, {0,2,5,10}, {2,3,4,9}, {5,7,9,12}, {3,5,8,11}, {0,1,3,7}, {2,6,7,8}, {1,8,9,10}, {1,4,5,6}, {3,6,10,12}, {4,7,10,11}],
  [{0,1,5,9}, {0,2,3,12}, {1,7,10,12}, {1,3,6,11}, {3,4,5,10}, {0,6,8,10}, {4,6,9,12}, {1,2,4,8}, {3,7,8,9}, {2,9,10,11}, {2,5,6,7}, {0,4,7,11}, {5,8,11,12}],
  [{1,2,6,10}, {0,1,3,4}, {0,2,8,11}, {2,4,7,12}, {4,5,6,11}, {1,7,9,11}, {0,5,7,10}, {2,3,5,9}, {4,8,9,10}, {3,10,11,12}, {3,6,7,8}, {1,5,8,12}, {0,6,9,12}]
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem feasible13 : Feasible 13 55 :=
  feasible_certificate cert13 (by decide)


private theorem minimum10 : Minimum 10 42 := by
  refine ⟨feasible10,?_⟩
  rintro m ⟨c,hc⟩
  have h := count_families c 5 (fun j => small_bound c hc (Or.inl rfl) j)
  change 210 ≤ m*5 at h
  omega

private theorem minimum11 : Minimum 11 55 := by
  refine ⟨restrict_feasible (by decide) feasible13,?_⟩
  rintro m ⟨c,hc⟩
  have h := count_families c 6 (fun j => small_bound c hc (Or.inr rfl) j)
  change 330 ≤ m*6 at h
  omega

private theorem minimum12 : Minimum 12 55 := by
  refine ⟨restrict_feasible (by decide) feasible13,?_⟩
  rintro m ⟨c,hc⟩
  have h := counting_bound c hc
  change 495 ≤ m*9 at h
  omega

private theorem minimum13 : Minimum 13 55 := by
  refine ⟨feasible13,?_⟩
  rintro m ⟨c,hc⟩
  exact clique_bound (by decide) c hc

end OMA.X_mo_363198

open OMA.X_mo_363198 in
theorem OMA.solution : type_of% @OMA.S_mo_363198.main := by
  refine ⟨⟨minimum10,minimum11,minimum12,minimum13⟩, @counting_bound, @residue_bounds,
    ?_, @large_consequences, fifteen_sixteen⟩
  intro n hn c
  exact ⟨⟨good_large,large_good⟩, fun h => large_residue hn (good_large h)⟩
