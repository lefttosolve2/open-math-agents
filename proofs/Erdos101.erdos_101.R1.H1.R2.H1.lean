import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2

/-!
Step Erdos101.erdos_101.R1.H1.R2.H1: rainbow four-partite extraction by averaging over 4-colorings.
Credit: @SlipstreamAI
-/

namespace OMA.P_Erdos101_R1_H1_R2_H1

open EuclideanGeometry
open scoped Classical

private noncomputable def part0 (S T : Finset ℝ²) (c : { x // x ∈ S } → Fin 4) : Finset ℝ² :=
  T.filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = 0)

private noncomputable def partI (S : Finset ℝ²) (i : Fin 4) (c : { x // x ∈ S } → Fin 4) : Finset ℝ² :=
  S.filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = i)

private def isRainbow (S T : Finset ℝ²) (c : { x // x ∈ S } → Fin 4)
    (L : AffineSubspace ℝ ℝ²) : Prop :=
  ((part0 S T c).filter (fun p => p ∈ L)).card = 1 ∧
  ((partI S 1 c).filter (fun p => p ∈ L)).card = 1 ∧
  ((partI S 2 c).filter (fun p => p ∈ L)).card = 1 ∧
  ((partI S 3 c).filter (fun p => p ∈ L)).card = 1

private lemma rainbow_count_ge {S T : Finset ℝ²} (hTS : T ⊆ S)
    {L : AffineSubspace ℝ ℝ²} (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hmeet : ∃ p ∈ T, p ∈ L) :
    4 ^ S.card ≤
      256 * ((Finset.univ : Finset ({ x // x ∈ S } → Fin 4)).filter
        (fun c => isRainbow S T c L)).card := by
  let P := S.filter (fun p => p ∈ L)
  have hPcard : P.card = 4 := OMA.R_Erdos101_erdos_101_R1.four_points hfour
  have hPS : P ⊆ S := Finset.filter_subset _ S
  obtain ⟨p0, hp0T, hp0L⟩ := hmeet
  have hp0S : p0 ∈ S := hTS hp0T
  have hp0P : p0 ∈ P := Finset.mem_filter.mpr ⟨hp0S, hp0L⟩
  have herase_card : (P.erase p0).card = 3 := by
    rw [Finset.card_erase_of_mem hp0P, hPcard]
  obtain ⟨p1, p2, p3, h12, h13, h23, herase⟩ := Finset.card_eq_three.mp herase_card
  have hp1e : p1 ∈ P.erase p0 := by rw [herase]; simp
  have hp2e : p2 ∈ P.erase p0 := by rw [herase]; simp
  have hp3e : p3 ∈ P.erase p0 := by rw [herase]; simp
  have h10 : p1 ≠ p0 := (Finset.mem_erase.mp hp1e).1
  have h20 : p2 ≠ p0 := (Finset.mem_erase.mp hp2e).1
  have h30 : p3 ≠ p0 := (Finset.mem_erase.mp hp3e).1
  have hp1P : p1 ∈ P := (Finset.mem_erase.mp hp1e).2
  have hp2P : p2 ∈ P := (Finset.mem_erase.mp hp2e).2
  have hp3P : p3 ∈ P := (Finset.mem_erase.mp hp3e).2
  have hPeq : P = {p0, p1, p2, p3} := by
    rw [← Finset.insert_erase hp0P, herase]
  let R := S \ P
  have hRcard : R.card + 4 = S.card := by
    have h1 : (S \ P).card + P.card = S.card := Finset.card_sdiff_add_card_eq_card hPS
    dsimp only [R]
    omega
  let ext (f : { x // x ∈ R } → Fin 4) (x : { x // x ∈ S }) : Fin 4 :=
    if hR : x.1 ∈ R then f ⟨x.1, hR⟩
    else if x.1 = p0 then 0
    else if x.1 = p1 then 1
    else if x.1 = p2 then 2
    else 3
  have hext_p0 (f : { x // x ∈ R } → Fin 4) : ext f ⟨p0, hp0S⟩ = 0 := by
    have hnot : p0 ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hp0P
    simp [ext, hnot]
  have hext_p1 (f : { x // x ∈ R } → Fin 4) : ext f ⟨p1, (Finset.mem_filter.mp hp1P).1⟩ = 1 := by
    have hnot : p1 ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hp1P
    simp [ext, hnot, h10]
  have hext_p2 (f : { x // x ∈ R } → Fin 4) : ext f ⟨p2, (Finset.mem_filter.mp hp2P).1⟩ = 2 := by
    have hnot : p2 ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hp2P
    simp [ext, hnot, h20, h12.symm]
  have hext_p3 (f : { x // x ∈ R } → Fin 4) : ext f ⟨p3, (Finset.mem_filter.mp hp3P).1⟩ = 3 := by
    have hnot : p3 ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hp3P
    simp [ext, hnot, h30, h13.symm, h23.symm]
  have hmem_rainbow : ∀ f : { x // x ∈ R } → Fin 4,
      ext f ∈ (Finset.univ : Finset ({ x // x ∈ S } → Fin 4)).filter
        (fun c => isRainbow S T c L) := by
    intro f
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · have hset : (part0 S T (ext f)).filter (fun p => p ∈ L) = {p0} := by
        ext p
        simp only [part0, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hpT, hpS, hc0⟩, hpL⟩
          have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hpS, hpL⟩
          rw [hPeq] at hpP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
          rcases hpP with rfl | rfl | rfl | rfl
          · rfl
          · rw [hext_p1] at hc0; exact absurd hc0 (by decide)
          · rw [hext_p2] at hc0; exact absurd hc0 (by decide)
          · rw [hext_p3] at hc0; exact absurd hc0 (by decide)
        · rintro rfl
          exact ⟨⟨hp0T, hp0S, hext_p0 f⟩, hp0L⟩
      rw [hset, Finset.card_singleton]
    · have hset : (partI S 1 (ext f)).filter (fun p => p ∈ L) = {p1} := by
        ext p
        simp only [partI, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hpS, _, hc1⟩, hpL⟩
          have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hpS, hpL⟩
          rw [hPeq] at hpP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
          rcases hpP with rfl | rfl | rfl | rfl
          · rw [hext_p0] at hc1; exact absurd hc1 (by decide)
          · rfl
          · rw [hext_p2] at hc1; exact absurd hc1 (by decide)
          · rw [hext_p3] at hc1; exact absurd hc1 (by decide)
        · rintro rfl
          exact ⟨⟨(Finset.mem_filter.mp hp1P).1, (Finset.mem_filter.mp hp1P).1, hext_p1 f⟩,
            (Finset.mem_filter.mp hp1P).2⟩
      rw [hset, Finset.card_singleton]
    · have hset : (partI S 2 (ext f)).filter (fun p => p ∈ L) = {p2} := by
        ext p
        simp only [partI, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hpS, _, hc2⟩, hpL⟩
          have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hpS, hpL⟩
          rw [hPeq] at hpP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
          rcases hpP with rfl | rfl | rfl | rfl
          · rw [hext_p0] at hc2; exact absurd hc2 (by decide)
          · rw [hext_p1] at hc2; exact absurd hc2 (by decide)
          · rfl
          · rw [hext_p3] at hc2; exact absurd hc2 (by decide)
        · rintro rfl
          exact ⟨⟨(Finset.mem_filter.mp hp2P).1, (Finset.mem_filter.mp hp2P).1, hext_p2 f⟩,
            (Finset.mem_filter.mp hp2P).2⟩
      rw [hset, Finset.card_singleton]
    · have hset : (partI S 3 (ext f)).filter (fun p => p ∈ L) = {p3} := by
        ext p
        simp only [partI, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hpS, _, hc3⟩, hpL⟩
          have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hpS, hpL⟩
          rw [hPeq] at hpP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
          rcases hpP with rfl | rfl | rfl | rfl
          · rw [hext_p0] at hc3; exact absurd hc3 (by decide)
          · rw [hext_p1] at hc3; exact absurd hc3 (by decide)
          · rw [hext_p2] at hc3; exact absurd hc3 (by decide)
          · rfl
        · rintro rfl
          exact ⟨⟨(Finset.mem_filter.mp hp3P).1, (Finset.mem_filter.mp hp3P).1, hext_p3 f⟩,
            (Finset.mem_filter.mp hp3P).2⟩
      rw [hset, Finset.card_singleton]
  have hinj : Set.InjOn ext (Finset.univ : Finset ({ x // x ∈ R } → Fin 4)) := by
    intro f _ g _ hfg
    funext ⟨x, hxR⟩
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxR).1
    have hval := congrFun hfg ⟨x, hxS⟩
    simpa [ext, hxR] using hval
  have hle : (Finset.univ : Finset ({ x // x ∈ R } → Fin 4)).card ≤
      ((Finset.univ : Finset ({ x // x ∈ S } → Fin 4)).filter
        (fun c => isRainbow S T c L)).card :=
    Finset.card_le_card_of_injOn ext (fun f _ => hmem_rainbow f) hinj
  have hdom : (Finset.univ : Finset ({ x // x ∈ R } → Fin 4)).card = 4 ^ R.card := by
    simp [Fintype.card_pi]
  rw [hdom] at hle
  calc
    4 ^ S.card = 4 ^ (R.card + 4) := by rw [hRcard]
    _ = 256 * 4 ^ R.card := by rw [pow_add]; ring
    _ ≤ 256 * ((Finset.univ : Finset ({ x // x ∈ S } → Fin 4)).filter
          (fun c => isRainbow S T c L)).card := Nat.mul_le_mul_left 256 hle

private lemma solve_H1 : OMA.R_Erdos101_erdos_101_R1_H1_R2.H1 := by
  intro δ hδ
  refine ⟨δ / 256, by positivity, 0, ?_⟩
  intro S T _ hTS _ A hAdense hA
  let C : Finset ({ x // x ∈ S } → Fin 4) := Finset.univ
  have hCcard : C.card = 4 ^ S.card := by
    simp [C, Fintype.card_pi]
  have hCne : C.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c0, _, hc0max⟩ := C.exists_max_image
    (fun c => (A.filter (fun L => isRainbow S T c L)).card) hCne
  have hswap :
      (∑ L ∈ A, (C.filter (fun c => isRainbow S T c L)).card) =
        ∑ c ∈ C, (A.filter (fun L => isRainbow S T c L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L c => isRainbow S T c L)
  have hbound : A.card * 4 ^ S.card ≤
      256 * (4 ^ S.card * (A.filter (fun L => isRainbow S T c0 L)).card) := by
    calc
      A.card * 4 ^ S.card = ∑ _L ∈ A, 4 ^ S.card := by simp
      _ ≤ ∑ L ∈ A, 256 * (C.filter (fun c => isRainbow S T c L)).card :=
        Finset.sum_le_sum fun L hL => rainbow_count_ge hTS (hA L hL).1 (hA L hL).2
      _ = 256 * ∑ L ∈ A, (C.filter (fun c => isRainbow S T c L)).card := by
        rw [Finset.mul_sum]
      _ = 256 * ∑ c ∈ C, (A.filter (fun L => isRainbow S T c L)).card := by
        rw [hswap]
      _ ≤ 256 * ∑ _c ∈ C, (A.filter (fun L => isRainbow S T c0 L)).card :=
        Nat.mul_le_mul_left 256 (Finset.sum_le_sum hc0max)
      _ = 256 * (4 ^ S.card * (A.filter (fun L => isRainbow S T c0 L)).card) := by
        simp [hCcard]
  have hpos : 0 < 4 ^ S.card := pow_pos (by norm_num) S.card
  have hAB : A.card ≤ 256 * (A.filter (fun L => isRainbow S T c0 L)).card := by
    have h1 : 4 ^ S.card * A.card ≤
        4 ^ S.card * (256 * (A.filter (fun L => isRainbow S T c0 L)).card) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h1 hpos
  have hABR : (A.card : ℝ) ≤ 256 * ((A.filter (fun L => isRainbow S T c0 L)).card : ℝ) := by
    exact_mod_cast hAB
  refine ⟨part0 S T c0, partI S 1 c0, partI S 2 c0, partI S 3 c0,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    ?_, ?_, ?_, ?_, ?_, ?_,
    A.filter (fun L => isRainbow S T c0 L), Finset.filter_subset _ _, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun p hp0 hp1 => by
      obtain ⟨_, hS, h0⟩ := Finset.mem_filter.mp hp0
      obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hp1
      exact absurd (h0.symm.trans h1) (by decide)
  · exact Finset.disjoint_left.mpr fun p hp0 hp2 => by
      obtain ⟨_, hS, h0⟩ := Finset.mem_filter.mp hp0
      obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2
      exact absurd (h0.symm.trans h2) (by decide)
  · exact Finset.disjoint_left.mpr fun p hp0 hp3 => by
      obtain ⟨_, hS, h0⟩ := Finset.mem_filter.mp hp0
      obtain ⟨_, _, h3⟩ := Finset.mem_filter.mp hp3
      exact absurd (h0.symm.trans h3) (by decide)
  · exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨_, hS, h1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2
      exact absurd (h1.symm.trans h2) (by decide)
  · exact Finset.disjoint_left.mpr fun p hp1 hp3 => by
      obtain ⟨_, hS, h1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨_, _, h3⟩ := Finset.mem_filter.mp hp3
      exact absurd (h1.symm.trans h3) (by decide)
  · exact Finset.disjoint_left.mpr fun p hp2 hp3 => by
      obtain ⟨_, hS, h2⟩ := Finset.mem_filter.mp hp2
      obtain ⟨_, _, h3⟩ := Finset.mem_filter.mp hp3
      exact absurd (h2.symm.trans h3) (by decide)
  · nlinarith only [hAdense, hABR]
  · intro L hL
    exact (Finset.mem_filter.mp hL).2

end OMA.P_Erdos101_R1_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H1 :=
  OMA.P_Erdos101_R1_H1_R2_H1.solve_H1
