import FormalConjectures.ErdosProblems.«1034»
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Filter Finset SimpleGraph

namespace OMA.E1034

private abbrev V (a m : ℕ) := Fin a ⊕ (Fin m ⊕ Fin m)
private abbrev lt {a m : ℕ} (x : Fin m) : V a m := .inr (.inl x)
private abbrev rt {a m : ℕ} (y : Fin m) : V a m := .inr (.inr y)

private def gr (a m d : ℕ) : SimpleGraph (V a m) where
  Adj u v := match u, v with
    | .inl _, .inr _ | .inr _, .inl _ => True
    | .inr (.inl x), .inr (.inr y) | .inr (.inr y), .inr (.inl x) => (y - x).1 < d
    | _, _ => False
  symm := ⟨by rintro (u | u | u) (v | v | v) <;> exact id⟩
  loopless := ⟨by rintro (u | u | u) <;> exact id⟩

private instance (a m d : ℕ) : DecidableRel (gr a m d).Adj := by
  rintro (u | u | u) (v | v | v) <;> dsimp [gr] <;> infer_instance

private def part {a m : ℕ} : V a m → Fin 3
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2

private lemma part_inj {a m d k : ℕ} {T : Finset (V a m)} (hT : (gr a m d).IsNClique k T) :
    Set.InjOn part (T : Set (V a m)) := fun u hu v hv hp => by_contra fun huv => by
  have h := hT.isClique hu hv huv
  rcases u with u | u | u <;> rcases v with v | v | v <;> first | exact h | (dsimp [part] at hp; exact absurd hp (by decide))

private lemma edge_card (a m d : ℕ) [NeZero m] (hd : d ≤ m) :
    (gr a m d).edgeSet.ncard = m * (2 * a + d) := by
  let ctr : Finset (V a m) := univ.image .inl
  let ch (f : Fin m → V a m) (s : Fin m → Fin m) : Finset (V a m) :=
    (univ : Finset (Fin d)).image fun j => f (s (j.castLE hd))
  have hctr : ctr.card = a := by rw [card_image_of_injective _ Sum.inl_injective]; simp
  have hsub (y : Fin m) : (ch lt (y - ·)).card = d := by
    rw [card_image_of_injective _ fun _ _ h => (Fin.castLE_injective hd) <| by simpa using congrArg (y - ·) (Sum.inl.inj (Sum.inr.inj h))]; simp
  have hadd (x : Fin m) : (ch rt (x + ·)).card = d := by
    rw [card_image_of_injective _ fun _ _ h => (Fin.castLE_injective hd) (add_left_cancel (Sum.inr.inj (Sum.inr.inj h)))]; simp
  have hc (x : Fin a) : (gr a m d).degree (.inl x) = m + m := by
    have : (gr a m d).neighborFinset (.inl x) = univ.image .inr := by
      ext v; rw [mem_neighborFinset]; rcases v with v | v | v <;> simp [gr]
    rw [degree, this, card_image_of_injective _ Sum.inr_injective]; simp
  have hl (x : Fin m) : (gr a m d).degree (lt x) = a + d := by
    have h1 : (gr a m d).neighborFinset (lt x) = ctr ∪ ch rt (x + ·) := by
      ext v; rw [mem_neighborFinset]
      rcases v with v | v | v <;> simp only [mem_union, mem_image, mem_univ, true_and, ctr, ch, gr, lt, rt]
      · exact ⟨fun _ => .inl ⟨v, rfl⟩, fun _ => trivial⟩
      · simp
      · refine ⟨fun h => .inr ⟨⟨(v - x).1, h⟩, by rw [show (⟨(v - x).1, h⟩ : Fin d).castLE hd = v - x from Fin.ext rfl, add_sub_cancel]⟩, ?_⟩
        rintro (⟨_, h⟩ | ⟨j, h⟩); · cases h
        · obtain rfl := Sum.inr.inj (Sum.inr.inj h); simp [add_comm x]
    rw [degree, h1, card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.1 h1; obtain ⟨_, _, h⟩ := mem_image.1 h2; cases h), hctr, hadd]
  have hr (y : Fin m) : (gr a m d).degree (rt y) = a + d := by
    have h1 : (gr a m d).neighborFinset (rt y) = ctr ∪ ch lt (y - ·) := by
      ext v; rw [mem_neighborFinset]
      rcases v with v | v | v <;> simp only [mem_union, mem_image, mem_univ, true_and, ctr, ch, gr, lt, rt]
      · exact ⟨fun _ => .inl ⟨v, rfl⟩, fun _ => trivial⟩
      · refine ⟨fun h => .inr ⟨⟨(y - v).1, h⟩, by rw [show (⟨(y - v).1, h⟩ : Fin d).castLE hd = y - v from Fin.ext rfl, sub_sub_cancel]⟩, ?_⟩
        rintro (⟨_, h⟩ | ⟨j, h⟩); · cases h
        · obtain rfl := Sum.inl.inj (Sum.inr.inj h); simp
      · simp
    rw [degree, h1, card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.1 h1; obtain ⟨_, _, h⟩ := mem_image.1 h2; cases h), hctr, hsub]
  have h := (gr a m d).sum_degrees_eq_twice_card_edges
  simp only [V, Fintype.sum_sum_type, hc, hl, hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Set.ncard_eq_toFinset_card']; change (gr a m d).edgeFinset.card = _
  have : a * (m + m) + (m * (a + d) + m * (a + d)) = 2 * (m * (2 * a + d)) := by ring
  change a * (m + m) + (m * (a + d) + m * (a + d)) = 2 * (gr a m d).edgeFinset.card at h
  omega

private lemma tri_bound {a m d : ℕ} [NeZero m] (hd : d ≤ m) {T Y : Finset (V a m)}
    (hT : (gr a m d).IsNClique 3 T) (hY : Erdos1034.JoinedToTwo (gr a m d) T Y) : Y.card ≤ a + 2 * d := by
  have heq : T.image part = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [card_image_of_injOn (part_inj hT), hT.card_eq])
  have hv (i : Fin 3) : ∃ v ∈ T, part v = i := mem_image.1 (heq.symm ▸ mem_univ i)
  obtain ⟨c, hc, hpc⟩ := hv 0; obtain ⟨x, hx, hpx⟩ := hv 1; obtain ⟨y, hy, hpy⟩ := hv 2
  rcases c with c | c | c <;> try (dsimp [part] at hpc; exact absurd hpc (by decide))
  rcases x with x | x | x <;> try (dsimp [part] at hpx; exact absurd hpx (by decide))
  rcases y with y | y | y <;> try (dsimp [part] at hpy; exact absurd hpy (by decide))
  have hTeq : T = {.inl c, lt x, rt y} := (eq_of_subset_of_card_le (fun v hv => by
    simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption) <| by
    rw [hT.card_eq, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]).symm
  subst hTeq
  let L : Finset (V a m) := (univ : Finset (Fin d)).image fun j => lt (y - j.castLE hd)
  let R : Finset (V a m) := (univ : Finset (Fin d)).image fun j => rt (x + j.castLE hd)
  have hsub : Y ⊆ (univ.image .inl) ∪ (L ∪ R) := fun v hv => by
    rcases v with v | v | v
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · refine mem_union_right _ (mem_union_left _ ?_)
      have hlt : (y - v).1 < d := by_contra fun hbad => by
        obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY (lt v) hv
        simp only [mem_insert, mem_singleton] at hu hw
        have hone {z : V a m} (hz : z = .inl c ∨ z = lt x ∨ z = rt y) (hvz : (gr a m d).Adj (lt v) z) : z = .inl c := by
          rcases hz with rfl | rfl | rfl <;> [rfl; exact False.elim hvz; exact False.elim (hbad hvz)]
        exact huw ((hone hu hvu).trans (hone hw hvw).symm)
      exact mem_image.2 ⟨⟨(y - v).1, hlt⟩, mem_univ _, by rw [show (⟨(y - v).1, hlt⟩ : Fin d).castLE hd = y - v from Fin.ext rfl, sub_sub_cancel]⟩
    · refine mem_union_right _ (mem_union_right _ ?_)
      have hlt : (v - x).1 < d := by_contra fun hbad => by
        obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY (rt v) hv
        simp only [mem_insert, mem_singleton] at hu hw
        have hone {z : V a m} (hz : z = .inl c ∨ z = lt x ∨ z = rt y) (hvz : (gr a m d).Adj (rt v) z) : z = .inl c := by
          rcases hz with rfl | rfl | rfl <;> [rfl; exact False.elim (hbad hvz); exact False.elim hvz]
        exact huw ((hone hu hvu).trans (hone hw hvw).symm)
      exact mem_image.2 ⟨⟨(v - x).1, hlt⟩, mem_univ _, by rw [show (⟨(v - x).1, hlt⟩ : Fin d).castLE hd = v - x from Fin.ext rfl, add_sub_cancel]⟩
  calc Y.card ≤ ((univ.image (.inl : Fin a → V a m)) ∪ (L ∪ R)).card := card_le_card hsub
    _ ≤ (univ.image (.inl : Fin a → V a m)).card + (L.card + R.card) := (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ a + (d + d) := Nat.add_le_add (card_image_le.trans (by simp)) (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
    _ = a + 2 * d := by omega

private lemma feasible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ a m d : ℕ, 0 < m ∧ d ≤ m ∧ a + 2 * m = n ∧
      (n : ℝ) ^ 2 / 4 < (m : ℝ) * (2 * a + d) ∧ (a : ℝ) + 2 * d ≤ (2 * Real.sqrt 3 - 3 + ε) * n := by
  set s := Real.sqrt 3; let p := s / 6; let q := 7 * s / 6 - 2; let δ := min (ε / 4) (1 / 100)
  have hslo : (12 : ℝ) / 7 < s := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hshi : s ≤ 7 / 4 := (Real.sqrt_le_iff).2 (by norm_num)
  have hsq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _; have hδm : δ ≤ 1 / 100 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_ge ((8 : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8 : (8 : ℝ) ≤ δ * n := by simpa [mul_comm] using (div_le_iff₀ hδ).1 (hN.trans (by exact_mod_cast hn))
  let m := ⌊p * n⌋₊; let d := ⌊(q + δ) * n⌋₊; let a := n - 2 * m
  have hmhi : (m : ℝ) ≤ p * n := Nat.floor_le (by dsimp [p]; positivity)
  have hmlo : p * n - 1 < m := by linarith only [Nat.lt_floor_add_one (p * n)]
  have hdhi : (d : ℝ) ≤ (q + δ) * n := Nat.floor_le (by dsimp [q]; nlinarith)
  have hdlo : (q + δ) * n - 1 < d := by linarith only [Nat.lt_floor_add_one ((q + δ) * n)]
  have hmpos : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by dsimp [p] at *; nlinarith)
  have h2m : 2 * m ≤ n := by exact_mod_cast (show (2 : ℝ) * m ≤ n by dsimp [p] at *; nlinarith)
  have ha : (a : ℝ) = n - 2 * m := by dsimp [a]; rw [Nat.cast_sub h2m, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨a, m, d, hmpos, Nat.floor_mono (mul_le_mul_of_nonneg_right (by dsimp [p, q]; linarith) hn0), by dsimp [a]; omega, ?_, ?_⟩
  · have hfac : (s / 2 + δ) * n - 1 ≤ 2 * (a : ℝ) + d := by dsimp [p, q] at *; linarith
    have hcr : (p * n - 1) * ((s / 2 + δ) * n - 1) - (n : ℝ) ^ 2 / 4 =
        (p * δ * n - (p + s / 2 + δ)) * n + 1 := by dsimp [p]; linear_combination (n : ℝ) ^ 2 / 12 * hsq
    have : (n : ℝ) ^ 2 / 4 < (p * n - 1) * ((s / 2 + δ) * n - 1) := by dsimp [p] at *; nlinarith
    exact this.trans_le (mul_le_mul hmlo.le hfac (by nlinarith) (Nat.cast_nonneg m))
  · dsimp [p, q] at *; nlinarith

end OMA.E1034

open Filter Finset SimpleGraph OMA.E1034 in
theorem OMA.solution : type_of% @Erdos1034.erdos_1034.variants.k4_free := fun ε hε => by
  filter_upwards [feasible ε hε] with n ⟨a, m, d, hm, hd, hsum, he, hb⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  let e := Fintype.equivFinOfCardEq (show Fintype.card (V a m) = n by simp [V]; omega)
  let G := (gr a m d).comap e.symm
  classical
  have mC {k : ℕ} {T : Finset (Fin n)} (hT : G.IsNClique k T) : (gr a m d).IsNClique k (T.map e.symm.toEmbedding) :=
    ⟨fun x hx y hy hxy => by
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hx; obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
      exact hT.isClique hu hv fun huv => hxy (congrArg e.symm huv), (card_map _).trans hT.card_eq⟩
  refine ⟨G, fun T hT => by
    have h : ((T.map e.symm.toEmbedding).image part).card ≤ 3 := (card_le_univ _).trans_eq (Fintype.card_fin 3)
    rw [card_image_of_injOn (part_inj (mC hT)), (mC hT).card_eq] at h; omega, ?_, fun T hT Y hY => ?_⟩
  · have heq : G.edgeSet.ncard = (gr a m d).edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      exact (SimpleGraph.Iso.comap e.symm (gr a m d)).card_edgeFinset_eq
    rw [heq, edge_card a m d hd]; push_cast; exact he
  · have hy : Erdos1034.JoinedToTwo (gr a m d) (T.map e.symm.toEmbedding) (Y.map e.symm.toEmbedding) := fun y hy => by
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hy; obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY v hv
      exact ⟨e.symm u, mem_map.2 ⟨u, hu, rfl⟩, e.symm w, mem_map.2 ⟨w, hw, rfl⟩, fun h => huw (e.symm.injective h), hvu, hvw⟩
    have hh := tri_bound hd (mC hT) hy; rw [card_map] at hh
    exact (show (Y.card : ℝ) ≤ a + 2 * d by exact_mod_cast hh).trans hb
