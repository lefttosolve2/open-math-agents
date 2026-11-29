import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H1_R1

open EuclideanGeometry
open scoped Classical Finset

lemma points_on_line_le (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hS (T : Set ℝ²) (Finset.coe_subset.mpr (hT.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hT hp)).2
  exact ⟨r, hr.symm⟩

lemma line_eq_of_mem_linesWithPointsFor {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

lemma select_pencil (Y : Finset ℝ²) (u : ℝ²) (cap : NonCollinearFor 5 (Y : Set ℝ²)) :
    ∃ X ⊆ Y, Y.card ≤ 4 * X.card ∧ Set.InjOn (fun p => line[ℝ, u, p]) (X : Set ℝ²) := by
  classical
  let f := fun p : ℝ² => line[ℝ, u, p]
  obtain ⟨s, hs, hi, he⟩ := (Set.surjOn_image (s := (Y : Set ℝ²)) (f := f)).exists_subset_injOn_image_eq
  let X := (Y.finite_toSet.subset hs).toFinset
  have hx : (X : Set ℝ²) = s := Set.Finite.coe_toFinset _
  refine ⟨X, Finset.coe_subset.mp (hx ▸ hs), ?_, hx ▸ hi⟩
  have him : X.image f = Y.image f := by
    exact Finset.coe_injective (by simpa only [Finset.coe_image, hx] using he)
  calc
    Y.card = ∑ L ∈ X.image f, (Y.filter (fun p => f p = L)).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => him ▸ Finset.mem_image_of_mem f hp)
    _ ≤ ∑ _L ∈ X.image f, 4 := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hL
      apply le_trans (Finset.card_le_card _) (points_on_line_le Y cap u a)
      intro p hp
      obtain ⟨hy, eq⟩ := Finset.mem_filter.mp hp
      change line[ℝ, u, p] = line[ℝ, u, a] at eq
      exact Finset.mem_filter.mpr ⟨hy, eq ▸ right_mem_affineSpan_pair ℝ u p⟩
    _ ≤ 4 * X.card := by simp [Finset.card_image_of_injOn (hx ▸ hi : Set.InjOn f (X : Set ℝ²)), Nat.mul_comm]

/-- Count admissible ordered pairs at one pivot, discarding anchor secants. -/
lemma localCount :
  ∀ (T B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (p : ℝ²) (D : ℕ),
    NonCollinearFor 5 (T : Set ℝ²) → p ∈ T → B ⊆ T →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    D ≤ (A.filter (fun L => p ∈ L)).card → 8 * (B.card + 1) ≤ D →
    D ^ 2 ≤ 4 * ((T ×ˢ T).filter (fun z =>
      z.1 ≠ z.2 ∧ (∀ b ∈ B, b ∉ line[ℝ, z.1, z.2]) ∧
      p ∉ line[ℝ, z.1, z.2] ∧ line[ℝ, z.1, p] ∈ A ∧ line[ℝ, z.2, p] ∈ A)).card := by
  classical
  intro T B A p D cap hp hBT hA hdeg budget
  let E := T.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ A)
  have deg : D ≤ E.card := by
    apply hdeg.trans
    apply le_trans (Finset.card_le_card (t := E.image (fun q => line[ℝ, q, p])) _) Finset.card_image_le
    intro L hL
    obtain ⟨hm, hpL⟩ := Finset.mem_filter.mp hL
    have rich := hA L hm
    have he : ((T.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
      ext q
      simp [and_comm]
    have four : (T.filter (fun q => q ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, he, rich.2]
    obtain ⟨q, hq, hne⟩ : ∃ q ∈ T.filter (fun q => q ∈ L), q ≠ p := by
      by_contra! h
      have le := Finset.card_le_card (show T.filter (fun q => q ∈ L) ⊆ {p} from
        fun q hq => Finset.mem_singleton.mpr (h q hq))
      simp [four] at le
    obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hq
    have eq := line_eq_of_mem_linesWithPointsFor rich hqL hpL hne
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqT, hne, eq ▸ hm⟩, eq⟩
  let U := E \ B
  let blocked (u : ℝ²) := (insert p B).biUnion (fun a => T.filter (fun v => v ∈ line[ℝ, u, a]))
  let V (u : ℝ²) := E \ blocked u
  have leftBound : D ≤ 2 * U.card := by
    have := Finset.card_le_card_sdiff_add_card (s := E) (t := B)
    change D ≤ 2 * (E \ B).card
    omega
  have rightBound (u : ℝ²) : D ≤ 2 * (V u).card := by
    have loss : (blocked u).card ≤ (B.card + 1) * 4 := calc
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ insert p B, 4 := Finset.sum_le_sum (fun a _ => points_on_line_le T cap u a)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right 4 (Finset.card_insert_le p B)
    have := Finset.card_le_card_sdiff_add_card (s := E) (t := blocked u)
    change D ≤ 2 * (E \ blocked u).card
    omega
  let pairs := U.sigma V
  have cost : D ^ 2 ≤ 4 * pairs.card := by
    have sumBound := Finset.sum_le_sum (s := U) (fun u _ => rightBound u)
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at sumBound
    have prod := Nat.mul_le_mul_right D leftBound
    change D ^ 2 ≤ 4 * (U.sigma V).card
    rw [Finset.card_sigma]
    nlinarith
  apply cost.trans (Nat.mul_le_mul_left 4 _)
  apply Finset.card_le_card_of_injOn (fun e : Sigma (fun _ : ℝ² => ℝ²) => (e.1, e.2))
  · intro e he
    obtain ⟨hu, hv⟩ := Finset.mem_sigma.mp he
    obtain ⟨hue, huB⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hve, hvB⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨huT, hup, huA⟩ := Finset.mem_filter.mp hue
    obtain ⟨hvT, _, hvA⟩ := Finset.mem_filter.mp hve
    have avoid (a : ℝ²) (ha : a ∈ insert p B) : e.2 ∉ line[ℝ, e.1, a] :=
      fun h => hvB (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hvT, h⟩⟩)
    have huv : e.1 ≠ e.2 := fun h => avoid p (by simp) (h ▸ left_mem_affineSpan_pair ℝ e.1 p)
    have clean (a : ℝ²) (ha : a ∈ insert p B) (hne : e.1 ≠ a) : a ∉ line[ℝ, e.1, e.2] := by
      intro haL
      apply avoid a ha
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ e.1 e.2) haL hne]
      exact right_mem_affineSpan_pair ℝ _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huT, hvT⟩, huv,
      fun b hb => clean b (Finset.mem_insert_of_mem hb) (fun h => huB (h ▸ hb)),
      clean p (by simp) hup, huA, hvA⟩
  · rintro ⟨a,b⟩ _ ⟨a',b'⟩ _ h
    simpa using h

/-- Average a finite incidence relation over its second coordinate. -/
lemma average :
  ∀ (W : Finset ℝ²) (P : Finset (ℝ² × ℝ²)) (r : ℝ² → ℝ² × ℝ² → Prop) (d : ℝ),
    P.Nonempty → (∀ p ∈ W, d ≤ ((P.filter (r p)).card : ℝ)) →
    ∃ z ∈ P, d * W.card ≤ (P.card : ℝ) * (W.filter (fun p => r p z)).card := by
  classical
  intro W P r d hP hd
  obtain ⟨z, hz, hmax⟩ := P.exists_max_image (fun z => (W.filter (fun p => r p z)).card) hP
  refine ⟨z, hz, ?_⟩
  calc
    _ = ∑ _p ∈ W, d := by simp [mul_comm]
    _ ≤ ∑ p ∈ W, ((P.filter (r p)).card : ℝ) := Finset.sum_le_sum hd
    _ = ∑ b ∈ P, ((W.filter (fun p => r p b)).card : ℝ) := by
      exact_mod_cast (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := P) r)
    _ ≤ ∑ _b ∈ P, ((W.filter (fun p => r p z)).card : ℝ) :=
      Finset.sum_le_sum fun b hb => by exact_mod_cast hmax b hb
    _ = _ := by simp

/-- Select simultaneous representatives of two pencils on a finite point set. -/
lemma thin :
  ∀ (Y : Finset ℝ²) (u v : ℝ²), NonCollinearFor 5 (Y : Set ℝ²) →
    ∃ X ⊆ Y, Y.card ≤ 16 * X.card ∧
      Set.InjOn (fun p => line[ℝ, u, p]) (X : Set ℝ²) ∧
      Set.InjOn (fun p => line[ℝ, v, p]) (X : Set ℝ²) := by
  intro Y u v cap
  obtain ⟨S, hs, hsc, hi⟩ := select_pencil Y u cap
  obtain ⟨X, hx, hxc, hj⟩ := select_pencil S v (cap.subset (Finset.coe_subset.mpr hs))
  exact ⟨X, hx.trans hs, by omega, hi.mono (Finset.coe_subset.mpr hx), hj⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H1_R1

open OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H1_R1 EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2.H1 := by
  classical
  intro C c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (max (16 / c) (256 * (C : ℝ) / c ^ 2))
  refine ⟨c ^ 3 / 64, by positivity, N, ?_⟩
  intro T B W D A hn h5 hBT hB hWT hw hd hA hdeg
  have ht : max (16 / c) (256 * (C : ℝ) / c ^ 2) < (T.card : ℝ) :=
    hN.trans_le (by exact_mod_cast hn)
  have hsmall := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt ht)
  have hlarge := (div_lt_iff₀ (sq_pos_of_pos hc)).mp ((le_max_right _ _).trans_lt ht)
  have hpos : 0 < (T.card : ℝ) := (div_pos (by norm_num) hc).trans ((le_max_left _ _).trans_lt ht)
  have hB' : (B.card : ℝ) ^ 2 ≤ (C : ℝ) * T.card := by exact_mod_cast hB
  have hbnd : 16 * (B.card : ℝ) ≤ c * T.card := by
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_right hlarge hpos,
      mul_self_lt_mul_self (by positivity : 0 ≤ c * (T.card : ℝ)) bad]
  have budget : 8 * (B.card + 1) ≤ D := by
    exact_mod_cast (show 8 * ((B.card : ℝ) + 1) ≤ D by linarith)
  let r (p : ℝ²) (z : ℝ² × ℝ²) := z.1 ≠ z.2 ∧ (∀ b ∈ B, b ∉ line[ℝ, z.1, z.2]) ∧
    p ∉ line[ℝ, z.1, z.2] ∧ line[ℝ, z.1, p] ∈ A ∧ line[ℝ, z.2, p] ∈ A
  have hT : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨z, hz, hzcount⟩ := average W (T ×ˢ T) r ((c * T.card) ^ 2 / 4)
    (hT.product hT) (by
      intro p hp
      have low := localCount T B A p D h5 (hWT hp) hBT hA (hdeg p hp) budget
      change D ^ 2 ≤ 4 * ((T ×ˢ T).filter (r p)).card at low
      have low' : (D : ℝ) ^ 2 ≤ 4 * (((T ×ˢ T).filter (r p)).card : ℝ) := by exact_mod_cast low
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      apply (pow_le_pow_left₀ (by positivity) hd 2).trans
      rw [mul_comm]
      convert low' using 1 <;> congr 4)
  let Y := W.filter (fun p => r p z)
  have sub : Y ⊆ W := Finset.filter_subset ..
  obtain ⟨X, hs, hsize, hi, hj⟩ := thin Y z.1 z.2 (h5.subset (Finset.coe_subset.mpr (sub.trans hWT)))
  simp only [Finset.card_product, Nat.cast_mul] at hzcount
  have hcount : (c * T.card) ^ 2 / 4 * W.card ≤ (T.card : ℝ) * T.card * Y.card := by
    convert hzcount using 1 <;> dsimp only [Y] <;> congr 4
  have scaled := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (c * (T.card : ℝ)) ^ 2 / 4)
  have hy : c ^ 3 / 4 * T.card ≤ (Y.card : ℝ) := by
    apply le_of_mul_le_mul_left (a := (T.card : ℝ) ^ 2) _ (by positivity)
    nlinarith
  have hY : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < c ^ 3 / 4 * T.card) hy))
  obtain ⟨q, hq⟩ := hY
  have good := (Finset.mem_filter.mp hq).2
  have sx : (Y.card : ℝ) ≤ 16 * (X.card : ℝ) := by exact_mod_cast hsize
  exact ⟨z.1, (Finset.mem_product.mp hz).1, z.2, (Finset.mem_product.mp hz).2,
    good.1, good.2.1, X, hs.trans sub, by linarith, fun p hp => (Finset.mem_filter.mp (hs hp)).2.2.2, hi, hj⟩
