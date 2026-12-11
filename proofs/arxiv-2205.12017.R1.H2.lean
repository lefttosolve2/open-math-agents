import OMAReductions.R_arxiv_2205_12017_R1

-- Credit: @Typelin (proof and certificates), @vincentkoc (certificate verification)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/184867
-- Evaluate the closed Boolean certificates in the kernel when constructing their proofs.

open OMA.S_arxiv_2205_12017

namespace Seq9Proof
lemma add_right_eq_zero_of_eq {G : Type} [AddCommGroup G] {x y : G} (h : x = x + y) : y = 0 := by
  have h1 : x + 0 = x + y := by rw [add_zero]; exact h
  exact (add_left_cancel h1).symm
lemma add_left_eq_zero_of_eq {G : Type} [AddCommGroup G] {x y : G} (h : y = x + y) : x = 0 := by
  rw [add_comm] at h
  exact add_right_eq_zero_of_eq h
lemma sequenceable_iff_drop_sum {G : Type} [AddCommGroup G] (l : List G) :
    (∀ i j, i < j → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) ↔
    (∀ i j, i < j → j ≤ l.length → ¬(i = 0 ∧ j = l.length) → ((l.take j).drop i).sum ≠ 0) := by
  constructor
  · intro h i j hij hj hne hsum
    have hsplit : l.take j = l.take i ++ (l.take j).drop i := by
      have : (l.take j).take i = l.take i := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
      rw [← this, List.take_append_drop]
    have hsum' : (l.take j).sum = (l.take i).sum + ((l.take j).drop i).sum := by
      conv_lhs => rw [hsplit]
      exact List.sum_append
    rw [hsum, add_zero] at hsum'
    exact hne (h i j hij hj hsum'.symm)
  · intro h i j hij hj heq
    by_contra hne
    apply h i j hij hj hne
    have hsplit : l.take j = l.take i ++ (l.take j).drop i := by
      have : (l.take j).take i = l.take i := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
      rw [← this, List.take_append_drop]
    have hsum' : (l.take j).sum = (l.take i).sum + ((l.take j).drop i).sum := by
      conv_lhs => rw [hsplit]
      exact List.sum_append
    rw [heq] at hsum'
    exact add_right_eq_zero_of_eq hsum'
lemma take_drop_reverse {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l.length) :
    (l.reverse.take j).drop i = ((l.take (l.length - i)).drop (l.length - j)).reverse := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hj]
    omega
  · intro n h1 h2
    simp only [List.getElem_drop, List.getElem_take, List.getElem_reverse]
    congr 1
    simp only [List.length_drop, List.length_take] at h1 h2 ⊢
    simp only [List.length_reverse] at h1
    omega
lemma sequenceable_reverse {G : Type} [AddCommGroup G] (l : List G)
    (hl : ∀ i j, i < j → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) :
    ∀ i j, i < j → j ≤ l.reverse.length →
      (l.reverse.take i).sum = (l.reverse.take j).sum → i = 0 ∧ j = l.reverse.length := by
  rw [sequenceable_iff_drop_sum] at hl ⊢
  intro i j hij hj hne hsum
  simp only [List.length_reverse] at hj hne
  rw [take_drop_reverse l (Nat.le_of_lt hij) hj, List.sum_reverse] at hsum
  exact hl (l.length - j) (l.length - i) (by omega) (by omega) (by omega) hsum
lemma list_three_valid {G : Type} [AddCommGroup G] {x y z : G}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x + y ≠ 0) (hyz : y + z ≠ 0) :
    ∀ i j, i < j → j ≤ ([x, y, z] : List G).length →
      (([x, y, z] : List G).take i).sum = (([x, y, z] : List G).take j).sum →
      i = 0 ∧ j = ([x, y, z] : List G).length := by
  rw [sequenceable_iff_drop_sum]
  intro i j hij hj hne
  simp only [List.length_cons, List.length_nil] at hj hne
  interval_cases j <;> interval_cases i <;> simp_all
lemma sequenceable_card_three {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (h0 : (0 : G) ∉ A) (hcard : A.card = 3) : Sequenceable A := by
  rw [Finset.card_eq_three] at hcard
  rcases hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha : a ≠ 0 := fun h => h0 (by simp [h])
  have hb : b ≠ 0 := fun h => h0 (by simp [h])
  have hc : c ≠ 0 := fun h => h0 (by simp [h])
  by_cases hab0 : a + b = 0
  · refine ⟨[a, c, b], ?_, ?_, list_three_valid ha hc hb ?_ ?_⟩
    · simp [hab, hac, hbc.symm]
    · ext x; simp [or_comm]
    · intro h; apply hbc; exact add_left_cancel (hab0.trans h.symm)
    · intro h; apply hac; exact add_right_cancel (hab0.trans h.symm)
  · by_cases hbc0 : b + c = 0
    · refine ⟨[b, a, c], ?_, ?_, list_three_valid hb ha hc ?_ ?_⟩
      · simp [hab.symm, hac, hbc]
      · ext x; simp [or_left_comm]
      · rwa [add_comm]
      · intro h; apply hab; exact add_right_cancel (h.trans hbc0.symm)
    · refine ⟨[a, b, c], ?_, ?_, list_three_valid ha hb hc hab0 hbc0⟩
      · simp [hab, hac, hbc]
      · ext x; simp
lemma all_involution_of_closed_no_inv {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (h0 : (0 : G) ∉ A) (hcard : 2 ≤ A.card)
    (hnoinv : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ 0)
    (hclosed : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∈ insert 0 A) :
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∈ A) ∧ (∀ x ∈ A, x + x = 0) := by
  have hcl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∈ A := by
    intro x hx y hy hxy
    have hmem := hclosed x hx y hy hxy
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd h (hnoinv x hx y hy hxy)
    · exact h
  refine ⟨hcl, ?_⟩
  let F : G → Finset (G × G) := fun a => A.offDiag.filter (fun p => p.1 + p.2 = a)
  have hF_le : ∀ a ∈ A, (F a).card ≤ (A.erase a).card := by
    intro a _
    have hsub : (F a).image Prod.fst ⊆ A.erase a := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨u', v'⟩, hp, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_offDiag] at hp
      refine Finset.mem_erase.mpr ⟨?_, hp.1.1⟩
      intro hua
      subst hua
      exact h0 ((add_right_eq_zero_of_eq hp.2.symm) ▸ hp.1.2.1)
    have hinj : Set.InjOn Prod.fst (F a : Set (G × G)) := by
      intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, F, Finset.mem_filter] at hp1 hp2
      ext
      · exact heq
      · exact add_left_cancel (hp1.2.trans hp2.2.symm |> fun h => by rwa [heq] at h)
    calc (F a).card = ((F a).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (A.erase a).card := Finset.card_le_card hsub
  have hsum : ∑ a ∈ A, (F a).card = A.offDiag.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, F, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨a, _, hp, _⟩; exact hp
      · intro hp; exact ⟨u + v, hcl u hp.1 v hp.2.1 hp.2.2, hp, rfl⟩
    · intro a _ b _ hab
      change Disjoint (F a) (F b)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [F, Finset.mem_filter] at hp1 hp2
      exact hab (hp1.2.symm.trans hp2.2)
  have hoff : A.offDiag.card = ∑ a ∈ A, (A.erase a).card := by
    rw [Finset.offDiag_card]
    have : ∑ a ∈ A, (A.erase a).card = ∑ _a ∈ A, (A.card - 1) :=
      Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem ha
    rw [this, Finset.sum_const, smul_eq_mul]
    have : A.card * (A.card - 1) = A.card * A.card - A.card := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  have hF_eq : ∀ a ∈ A, (F a).card = (A.erase a).card := by
    have hsum_eq : ∑ a ∈ A, (F a).card = ∑ a ∈ A, (A.erase a).card := hsum.trans hoff
    intro a ha
    by_contra hne
    have hlt : (F a).card < (A.erase a).card := lt_of_le_of_ne (hF_le a ha) hne
    have hsum_lt : ∑ x ∈ A, (F x).card < ∑ x ∈ A, (A.erase x).card :=
      Finset.sum_lt_sum hF_le ⟨a, ha, hlt⟩
    exact ne_of_lt hsum_lt hsum_eq
  have hsurj : ∀ a ∈ A, ∀ u ∈ A, u ≠ a → ∃ v ∈ A, u ≠ v ∧ u + v = a := by
    intro a ha u hu hua
    have hinj : Set.InjOn Prod.fst (F a : Set (G × G)) := by
      intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, F, Finset.mem_filter] at hp1 hp2
      ext
      · exact heq
      · exact add_left_cancel (hp1.2.trans hp2.2.symm |> fun h => by rwa [heq] at h)
    have hsub : (F a).image Prod.fst ⊆ A.erase a := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨u', v'⟩, hp, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_offDiag] at hp
      refine Finset.mem_erase.mpr ⟨?_, hp.1.1⟩
      intro hwa; subst hwa
      exact h0 ((add_right_eq_zero_of_eq hp.2.symm) ▸ hp.1.2.1)
    have hcard_im : ((F a).image Prod.fst).card = (A.erase a).card := by
      rw [Finset.card_image_of_injOn hinj, hF_eq a ha]
    have heq_set : (F a).image Prod.fst = A.erase a :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_im.symm)
    have hu_mem : u ∈ (F a).image Prod.fst := by
      rw [heq_set]; exact Finset.mem_erase.mpr ⟨hua, hu⟩
    rcases Finset.mem_image.mp hu_mem with ⟨⟨u', v'⟩, hp, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_offDiag] at hp
    exact ⟨v', hp.1.2.1, hp.1.2.2, hp.2⟩
  intro x hx
  by_contra hxx
  have hex_a : ∃ a ∈ A, a ≠ x := by
    have hpos : 0 < (A.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
    exact ⟨a, Finset.mem_of_mem_erase ha, Finset.ne_of_mem_erase ha⟩
  rcases hex_a with ⟨a, ha, hax⟩
  rcases hsurj a ha x hx hax.symm with ⟨y, hy, hxy, hxy_a⟩
  have hay : a ≠ y := by
    intro h; subst h
    exact h0 ((add_left_eq_zero_of_eq hxy_a.symm) ▸ hx)
  rcases hsurj y hy a ha hay with ⟨z, hz, _, haz_y⟩
  have hxz : x + z = 0 := by
    have : x + y + (a + z) = a + y := by rw [hxy_a, haz_y]
    have : (x + z) + (a + y) = 0 + (a + y) := by abel_nf at this ⊢; exact this
    exact add_right_cancel this
  by_cases hzx : x = z
  · subst hzx; exact hxx hxz
  · exact hnoinv x hx z hz hzx hxz
/-- Helper for elementary abelian 2-group on 3 generators `a, b, c`. -/
def f2Combo {G : Type} [AddCommGroup G] (a b c : G) (x y z : Bool) : G :=
  (if x then a else 0) + (if y then b else 0) + (if z then c else 0)
lemma f2Bit_add {G : Type} [AddCommGroup G] {a : G} (ha2 : a + a = 0) (x y : Bool) :
    (if x then a else 0) + (if y then a else 0) = (if xor x y then a else 0) := by
  cases x <;> cases y <;> simp [ha2]
lemma f2Combo_add {G : Type} [AddCommGroup G] {a b c : G}
    (ha2 : a + a = 0) (hb2 : b + b = 0) (hc2 : c + c = 0)
    (x1 y1 z1 x2 y2 z2 : Bool) :
    f2Combo a b c x1 y1 z1 + f2Combo a b c x2 y2 z2 =
      f2Combo a b c (xor x1 x2) (xor y1 y2) (xor z1 z2) := by
  simp only [f2Combo, ← f2Bit_add ha2, ← f2Bit_add hb2, ← f2Bit_add hc2]
  abel
/-- Elementary abelian 2-group case for `4 ≤ A.card ≤ 9`: forces `A.card = 7` with explicit sequencing. -/
lemma sequenceable_of_closed_no_inv {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (h0 : (0 : G) ∉ A) (h4 : 4 ≤ A.card) (h9 : A.card ≤ 9)
    (hnoinv : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ 0)
    (hclosed : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∈ insert 0 A) :
    Sequenceable A := by
  obtain ⟨hcl, hinv⟩ := all_involution_of_closed_no_inv A h0 (by omega) hnoinv hclosed
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (A.erase a).card)
  have hba : b ≠ a := Finset.ne_of_mem_erase hb'
  have hb : b ∈ A := Finset.mem_of_mem_erase hb'
  have hab : a + b ∈ A := hcl a ha b hb hba.symm
  let S3 : Finset G := {a, b, a + b}
  have hS3_card : S3.card ≤ 3 := by
    change ({a, b, a + b} : Finset G).card ≤ 3
    have h1 := Finset.card_insert_le a ({b, a + b} : Finset G)
    have h2 := Finset.card_insert_le b ({a + b} : Finset G)
    simp only [Finset.card_singleton] at h2
    omega
  have hS3_sub : S3 ⊆ A := by
    intro x hx; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hdiff_pos : 0 < (A \ S3).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS3_sub]; omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp hdiff_pos
  have hc : c ∈ A := (Finset.mem_sdiff.mp hc').1
  have hc_not : c ∉ S3 := (Finset.mem_sdiff.mp hc').2
  have hca : c ≠ a := fun h => hc_not (by simp [S3, h])
  have hcb : c ≠ b := fun h => hc_not (by simp [S3, h])
  have hcab : c ≠ a + b := fun h => hc_not (by simp [S3, h])
  have hac : a + c ∈ A := hcl a ha c hc hca.symm
  have hbc : b + c ∈ A := hcl b hb c hc hcb.symm
  have habc : a + b + c ∈ A := hcl (a + b) hab c hc hcab.symm
  have ha2 : a + a = 0 := hinv a ha
  have hb2 : b + b = 0 := hinv b hb
  have hc2 : c + c = 0 := hinv c hc
  have hcombo_mem : ∀ x y z : Bool, (x || y || z) = true → f2Combo a b c x y z ∈ A := by
    intro x y z hne
    cases x <;> cases y <;> cases z <;> simp only [Bool.or_false, Bool.or_true,
      f2Combo, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hne ⊢
    · exact hc
    · exact hb
    · exact hbc
    · exact ha
    · exact hac
    · exact hab
    · exact habc
  have hcombo_inj : Function.Injective (fun p : Bool × Bool × Bool => f2Combo a b c p.1 p.2.1 p.2.2) := by
    intro p1 p2 heq
    dsimp only at heq
    by_contra hne
    have hxor_lem : ∀ q1 q2 : Bool × Bool × Bool, q1 ≠ q2 →
        (xor q1.1 q2.1 || xor q1.2.1 q2.2.1 || xor q1.2.2 q2.2.2) = true := by decide
    have hmem := hcombo_mem _ _ _ (hxor_lem p1 p2 hne)
    have hzero : f2Combo a b c (xor p1.1 p2.1) (xor p1.2.1 p2.2.1) (xor p1.2.2 p2.2.2) = 0 := by
      rw [← f2Combo_add ha2 hb2 hc2, heq, f2Combo_add ha2 hb2 hc2]
      simp [f2Combo]
    exact h0 (hzero ▸ hmem)
  let seqB : List (Bool × Bool × Bool) :=
    [(true, false, false), (false, true, false), (false, false, true),
     (true, true, false), (false, true, true), (true, true, true), (true, false, true)]
  let L : List G := seqB.map fun p => f2Combo a b c p.1 p.2.1 p.2.2
  have hdistinct : L.Nodup :=
    List.Nodup.map hcombo_inj (by decide : seqB.Nodup)
  have hL_sub : L.toFinset ⊆ A := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨⟨u, v, w⟩, hm, rfl⟩
    apply hcombo_mem
    have : ∀ p ∈ seqB, (p.1 || p.2.1 || p.2.2) = true := by decide
    exact this (u, v, w) hm
  have hL_card : L.toFinset.card = 7 := by
    rw [List.toFinset_card_of_nodup hdistinct]; rfl
  have h7le : 7 ≤ A.card := hL_card ▸ Finset.card_le_card hL_sub
  by_cases hA7 : A.card = 7
  · have hAeq : L.toFinset = A := Finset.eq_of_subset_of_card_le hL_sub (by omega)
    refine ⟨L, hdistinct, hAeq, ?_⟩
    let stepB : (Bool × Bool × Bool) → (Bool × Bool × Bool) → (Bool × Bool × Bool) :=
      fun acc p => (xor acc.1 p.1, xor acc.2.1 p.2.1, xor acc.2.2 p.2.2)
    let psumB : ℕ → Bool × Bool × Bool := fun n =>
      (seqB.take n).foldl stepB (false, false, false)
    have hps : ∀ n, (L.take n).sum = f2Combo a b c (psumB n).1 (psumB n).2.1 (psumB n).2.2 := by
      intro n
      have htake : L.take n = (seqB.take n).map (fun p => f2Combo a b c p.1 p.2.1 p.2.2) :=
        List.map_take.symm
      rw [htake]
      have hfold : ∀ (s : List (Bool × Bool × Bool)) (init : Bool × Bool × Bool),
          f2Combo a b c init.1 init.2.1 init.2.2 +
            (s.map fun p => f2Combo a b c p.1 p.2.1 p.2.2).sum =
          f2Combo a b c (s.foldl stepB init).1 (s.foldl stepB init).2.1 (s.foldl stepB init).2.2 := by
        intro s
        induction s with
        | nil => intro init; simp
        | cons hd tl ih =>
          intro init
          simp only [List.map_cons, List.sum_cons, List.foldl_cons, ← add_assoc,
            f2Combo_add ha2 hb2 hc2]
          exact ih (stepB init hd)
      have := hfold (seqB.take n) (false, false, false)
      simpa [f2Combo, psumB] using this
    intro i j hij hj hsum
    have hlen : L.length = 7 := rfl
    rw [hlen] at hj ⊢
    rw [hps i, hps j] at hsum
    have hp_eq : psumB i = psumB j := hcombo_inj hsum
    have hcheck : ∀ (i j : Fin 8), i.1 < j.1 → psumB i.1 = psumB j.1 → i.1 = 0 ∧ j.1 = 7 := by
      decide
    exact hcheck ⟨i, by omega⟩ ⟨j, by omega⟩ hij hp_eq
  · exfalso
    have hd_pos : 0 < (A \ L.toFinset).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hL_sub, hL_card]; omega
    obtain ⟨d, hd'⟩ := Finset.card_pos.mp hd_pos
    have hd : d ∈ A := (Finset.mem_sdiff.mp hd').1
    have hd_not : d ∉ L.toFinset := (Finset.mem_sdiff.mp hd').2
    let H0 : Finset G := Finset.univ.image (fun p : Bool × Bool × Bool => f2Combo a b c p.1 p.2.1 p.2.2)
    have hH0_eq : H0 = insert 0 L.toFinset := by
      ext x
      simp only [H0, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        List.mem_toFinset, L, List.mem_map]
      constructor
      · rintro ⟨⟨u, v, w⟩, rfl⟩
        cases u <;> cases v <;> cases w
        · left; simp [f2Combo]
        · right; exact ⟨(false, false, true), by decide, rfl⟩
        · right; exact ⟨(false, true, false), by decide, rfl⟩
        · right; exact ⟨(false, true, true), by decide, rfl⟩
        · right; exact ⟨(true, false, false), by decide, rfl⟩
        · right; exact ⟨(true, false, true), by decide, rfl⟩
        · right; exact ⟨(true, true, false), by decide, rfl⟩
        · right; exact ⟨(true, true, true), by decide, rfl⟩
      · rintro (rfl | ⟨p, _, rfl⟩)
        · exact ⟨(false, false, false), by simp [f2Combo]⟩
        · exact ⟨p, rfl⟩
    have hH0_card : H0.card = 8 := by
      rw [Finset.card_image_of_injective _ hcombo_inj]; rfl
    have hH0_closed : ∀ x ∈ H0, ∀ y ∈ H0, x + y ∈ H0 := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨p1, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨p2, _, rfl⟩
      rw [f2Combo_add ha2 hb2 hc2]
      exact Finset.mem_image.mpr ⟨(xor p1.1 p2.1, xor p1.2.1 p2.2.1, xor p1.2.2 p2.2.2),
        Finset.mem_univ _, rfl⟩
    let coset : Finset G := H0.image (fun x => d + x)
    have hcoset_sub : coset ⊆ A \ L.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rw [Finset.mem_sdiff]
      have hx' : x = 0 ∨ x ∈ L.toFinset := Finset.mem_insert.mp (hH0_eq ▸ hx)
      constructor
      · rcases hx' with rfl | hxL
        · simpa using hd
        · exact hcl d hd x (hL_sub hxL) (fun h => hd_not (h ▸ hxL))
      · intro hdxL
        have hdxH : d + x ∈ H0 := hH0_eq ▸ Finset.mem_insert_of_mem hdxL
        have hsumH : (d + x) + x ∈ H0 := hH0_closed (d + x) hdxH x hx
        have hx2 : x + x = 0 := by
          rcases hx' with rfl | hxL
          · simp
          · exact hinv x (hL_sub hxL)
        have hdH : d ∈ H0 := by
          have : (d + x) + x = d := by rw [add_assoc, hx2, add_zero]
          rwa [this] at hsumH
        rcases Finset.mem_insert.mp (hH0_eq ▸ hdH) with h | h
        · exact h0 (h ▸ hd)
        · exact hd_not h
    have hcoset_card : coset.card = 8 := by
      rw [Finset.card_image_of_injective _ (add_right_injective d), hH0_card]
    have hle : 8 ≤ (A \ L.toFinset).card := hcoset_card ▸ Finset.card_le_card hcoset_sub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hL_sub, hL_card] at hle
    omega
structure CertCfg where
  k : Nat
  m : Nat
  zs : Bool
  pos : Nat
def bpow (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 65536
  | 2 => 4294967296
  | 3 => 281474976710656
  | 4 => 18446744073709551616
  | 5 => 1208925819614629174706176
  | 6 => 79228162514264337593543950336
  | 7 => 5192296858534827628530496329220096
  | 8 => 340282366920938463463374607431768211456
  | Nat.succ n' => Nat.mul 65536 (bpow n')
def pow2 (n : Nat) : Nat :=
  match n with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144
  | 19 => 524288 | 20 => 1048576
  | Nat.succ n' => Nat.mul 2 (pow2 n')
def allOnes (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | Nat.succ k' => Nat.add (allOnes k') (bpow k')
def initPairs (m : Nat) : List Nat :=
  match m with
  | 0 => []
  | Nat.succ p => Nat.add (bpow (Nat.mul 2 p)) (bpow (Nat.add (Nat.mul 2 p) 1)) :: initPairs p
def initEqs (cfg : CertCfg) : List Nat :=
  (if cfg.zs then [allOnes cfg.k] else []) ++ (initPairs cfg.m).reverse
def lLen (cfg : CertCfg) : Nat :=
  if Nat.beq cfg.m 0 then Nat.sub cfg.k 1 else Nat.sub cfg.k (Nat.mul 2 cfg.m)
def blockIdx0 (pos x : Nat) : Nat :=
  if Nat.ble x 1 then pos
  else if Nat.ble x (Nat.add pos 1) then Nat.sub x 2
  else Nat.sub x 1
def cancelPairs (m mask : Nat) : Nat :=
  match m with
  | 0 => mask
  | Nat.succ p =>
    let b0 := pow2 (Nat.mul 2 p)
    let b1 := Nat.mul b0 2
    let h0 := Nat.beq (Nat.mod (Nat.div mask b0) 2) 1
    let h1 := Nat.beq (Nat.mod (Nat.div mask b1) 2) 1
    let mask' := if h0 && h1 then Nat.sub (Nat.sub mask b0) b1 else mask
    cancelPairs p mask'
def maskStats (k mask i cnt lo hi : Nat) : Nat × Nat × Nat :=
  match k with
  | 0 => (cnt, lo, hi)
  | Nat.succ k' =>
    if Nat.beq (Nat.mod mask 2) 1 then
      maskStats k' (Nat.div mask 2) (Nat.add i 1) (Nat.add cnt 1)
        (if Nat.beq cnt 0 then i else lo) i
    else
      maskStats k' (Nat.div mask 2) (Nat.add i 1) cnt lo hi
def maskBlockRange0 (pos k mask i mn mx : Nat) : Nat × Nat :=
  match k with
  | 0 => (mn, mx)
  | Nat.succ k' =>
    if Nat.beq (Nat.mod mask 2) 1 then
      let bi := blockIdx0 pos i
      let mn' := if Nat.ble bi mn then bi else mn
      let mx' := if Nat.ble mx bi then bi else mx
      maskBlockRange0 pos k' (Nat.div mask 2) (Nat.add i 1) mn' mx'
    else
      maskBlockRange0 pos k' (Nat.div mask 2) (Nat.add i 1) mn mx
def isMatchedPair (m lo hi : Nat) : Bool :=
  Nat.ble (Nat.add lo 1) (Nat.mul 2 m) && Nat.beq (Nat.mod lo 2) 0 && Nat.beq hi (Nat.add lo 1)
def isForbMask (cfg : CertCfg) (mask : Nat) : Bool :=
  if Nat.beq mask 0 then false
  else
    let (cnt, lo, hi) := maskStats cfg.k mask 0 0 0 0
    if Nat.beq cnt 1 then true
    else if Nat.beq cnt 2 && !isMatchedPair cfg.m lo hi then true
    else if !cfg.zs && Nat.beq cnt cfg.k then true
    else if cfg.zs && Nat.beq cnt (Nat.sub cfg.k 1) then true
    else if Nat.beq cfg.m 0 then
      let h0 := Nat.beq (Nat.mod mask 2) 1
      let h1 := Nat.beq (Nat.mod (Nat.div mask 2) 2) 1
      if h0 == h1 then
        let (mn, mx) := maskBlockRange0 cfg.pos cfg.k mask 0 99 0
        let exp := if h0 then Nat.sub cnt 1 else cnt
        Nat.beq (Nat.add (Nat.sub mx mn) 1) exp && !(Nat.beq mn 0 && Nat.beq mx (Nat.sub cfg.k 2))
      else false
    else
      Nat.ble (Nat.mul 2 cfg.m) lo &&
      Nat.beq (Nat.add (Nat.sub hi lo) 1) cnt &&
      !(cfg.zs && Nat.beq cnt (Nat.sub cfg.k (Nat.mul 2 cfg.m)))
def isForbPairMask (cfg : CertCfg) (pm nm : Nat) : Bool :=
  if Nat.beq nm 0 then isForbMask cfg pm
  else if Nat.beq pm 0 then isForbMask cfg nm
  else
    let (pc, _, _) := maskStats cfg.k pm 0 0 0 0
    let (nc, _, _) := maskStats cfg.k nm 0 0 0 0
    if Nat.beq pc 1 && Nat.beq nc 1 then true
    else if Nat.beq cfg.m 0 then
      (Nat.beq pm 3 && Nat.beq nc 1 && Nat.ble 4 nm) ||
      (Nat.beq nm 3 && Nat.beq pc 1 && Nat.ble 4 pm)
    else false
def getEq (eqs : List Nat) (idx : Nat) : Nat :=
  match eqs, idx with
  | [], _ => 0
  | e :: _, 0 => e
  | _ :: rest, Nat.succ n => getEq rest n
def evalUnit (pm nm pAcc nAcc pW nW : Nat) : List Nat → Nat × Nat × Nat × Nat
  | [] => (pAcc, nAcc, pW, nW)
  | e :: rest =>
    if Nat.beq pm 0 && Nat.beq nm 0 then (pAcc, nAcc, pW, nW)
    else
      let pBit := Nat.mod pm 2
      let nBit := Nat.mod nm 2
      let pAcc' := if Nat.beq pBit 1 then Nat.add pAcc e else pAcc
      let nAcc' := if Nat.beq nBit 1 then Nat.add nAcc e else nAcc
      evalUnit (Nat.div pm 2) (Nat.div nm 2) pAcc' nAcc' (Nat.add pW pBit) (Nat.add nW nBit) rest
def evalGen (eqs : List Nat) (rem fuel pAcc nAcc pW nW : Nat) : Nat × Nat × Nat × Nat :=
  match fuel with
  | 0 => (pAcc, nAcc, pW, nW)
  | Nat.succ fuel' =>
    if Nat.beq rem 0 then (pAcc, nAcc, pW, nW)
    else
      let idx := Nat.mod rem 16
      let zz := Nat.mod (Nat.div rem 16) 64
      let eq := getEq eqs idx
      if Nat.beq (Nat.mod zz 2) 1 then
        let c := Nat.div (Nat.add zz 1) 2
        evalGen eqs (Nat.div rem 1024) fuel' (Nat.add pAcc (Nat.mul c eq)) nAcc (Nat.add pW c) nW
      else
        let c := Nat.div zz 2
        evalGen eqs (Nat.div rem 1024) fuel' pAcc (Nat.add nAcc (Nat.mul c eq)) pW (Nat.add nW c)
def extractDiff (rem pA nA pm nm bit : Nat) : Option (Nat × Nat) :=
  match rem with
  | 0 => if Nat.beq pA nA then some (pm, nm) else none
  | Nat.succ rem' =>
    let pi := Nat.mod pA 65536
    let ni := Nat.mod nA 65536
    if Nat.beq pi ni then
      extractDiff rem' (Nat.div pA 65536) (Nat.div nA 65536) pm nm (Nat.mul bit 2)
    else if Nat.beq pi (Nat.add ni 1) then
      extractDiff rem' (Nat.div pA 65536) (Nat.div nA 65536) (Nat.add pm bit) nm (Nat.mul bit 2)
    else if Nat.beq ni (Nat.add pi 1) then
      extractDiff rem' (Nat.div pA 65536) (Nat.div nA 65536) pm (Nat.add nm bit) (Nat.mul bit 2)
    else none
def checkFormula (cfg : CertCfg) (eqs : List Nat) (f : Nat) : Bool :=
  let (pAcc, nAcc, pW, nW) :=
    if Nat.beq (Nat.mod f 2) 0 then
      let v := Nat.div f 2
      evalUnit (Nat.div v 1024) (Nat.mod v 1024) 0 0 0 0 eqs
    else
      evalGen eqs (Nat.div f 2) 12 0 0 0 0
  if Nat.ble pW 65534 && Nat.ble nW 65534 then
    match extractDiff cfg.k pAcc nAcc 0 0 1 with
    | some (pm, nm) => isForbPairMask cfg pm nm
    | none => false
  else false
def popAt : List Nat → Nat → Nat × List Nat
  | [], _ => (0, [])
  | x :: xs, 0 => (x, xs)
  | x :: xs, Nat.succ n =>
    let (v, rest) := popAt xs n
    (v, x :: rest)
def lehmerDigits (k r code : Nat) (acc : List Nat) : List Nat :=
  match k with
  | 0 => acc
  | Nat.succ k' =>
    lehmerDigits k' (Nat.add r 1) (Nat.div code r) (Nat.mod code r :: acc)
def applyDigits (avail : List Nat) : List Nat → List Nat
  | [] => []
  | d :: ds =>
    let (x, rest) := popAt avail d
    x :: applyDigits rest ds
def rangeList (n i : Nat) : List Nat :=
  match n with
  | 0 => []
  | Nat.succ n' => i :: rangeList n' (Nat.add i 1)
def decodeLehmer (k code : Nat) : List Nat :=
  applyDigits (rangeList k 0) (lehmerDigits k 1 code [])
def isForbAny (cfg : CertCfg) (mask : Nat) : Bool :=
  isForbMask cfg mask || (if Nat.beq cfg.m 0 then false else isForbMask cfg (cancelPairs cfg.m mask))
def collectEnd (cfg : CertCfg) (isStart : Bool) (ys : List Nat) (vec mask : Nat) : List Nat :=
  match ys with
  | [] => []
  | [y] =>
    if isStart then []
    else
      let vec' := Nat.add vec (bpow y)
      let mask' := Nat.add mask (pow2 y)
      if isForbAny cfg mask' then [] else [vec']
  | y :: ys' =>
    let vec' := Nat.add vec (bpow y)
    let mask' := Nat.add mask (pow2 y)
    let rest := collectEnd cfg isStart ys' vec' mask'
    if isForbAny cfg mask' then rest else vec' :: rest
def collectIntervals (cfg : CertCfg) (isStart : Bool) : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: xs =>
    collectEnd cfg isStart xs (bpow x) (pow2 x) ++ collectIntervals cfg false xs
structure BReader where
  cur : Nat
  rem : Nat
  ws : List Nat
  chunks : List (List Nat)
def BReader.ofChunks (chs : List (List Nat)) : BReader :=
  { cur := 0, rem := 0, ws := [], chunks := chs }
def BReader.refill (br : BReader) : BReader :=
  match br.ws with
  | w :: ws' => { cur := w, rem := 512, ws := ws', chunks := br.chunks }
  | [] =>
    match br.chunks with
    | [] => br
    | ch :: chs' =>
      match ch with
      | [] => br
      | w :: ws' => { cur := w, rem := 512, ws := ws', chunks := chs' }
def BReader.readBit (br : BReader) : Nat × BReader :=
  let br' := if Nat.beq br.rem 0 then br.refill else br
  (Nat.mod br'.cur 2, { cur := Nat.div br'.cur 2, rem := Nat.sub br'.rem 1, ws := br'.ws, chunks := br'.chunks })
def BReader.readBits (br : BReader) (n : Nat) : Nat × BReader :=
  if Nat.ble n br.rem then
    let p := pow2 n
    (Nat.mod br.cur p, { cur := Nat.div br.cur p, rem := Nat.sub br.rem n, ws := br.ws, chunks := br.chunks })
  else
    let lo := br.cur
    let got := br.rem
    let need := Nat.sub n got
    let br' := br.refill
    let p := pow2 need
    let hi := Nat.mod br'.cur p
    (Nat.add lo (Nat.mul hi (pow2 got)),
      { cur := Nat.div br'.cur p, rem := Nat.sub br'.rem need, ws := br'.ws, chunks := br'.chunks })
def BReader.readGenTerms (br : BReader) (cnt shift acc : Nat) : Nat × BReader :=
  match cnt with
  | 0 => (acc, br)
  | Nat.succ cnt' =>
    let (v, br') := br.readBits 10
    BReader.readGenTerms br' cnt' (Nat.mul shift 1024) (Nat.add acc (Nat.mul v shift))
inductive Action
  | leaf (f : Nat)
  | seq (a b : Action)
  | branch
  | escUnit
  | escGen
inductive HTree
  | leaf (act : Action)
  | node (l r : HTree)
inductive ATab
  | empty
  | one (a : Action)
  | split (l r : ATab)
def ATab.set (t : ATab) (idx depth : Nat) (val : Action) : ATab :=
  match depth with
  | 0 => ATab.one val
  | Nat.succ d =>
    match t with
    | ATab.split l r =>
      if Nat.beq (Nat.mod idx 2) 0 then ATab.split (ATab.set l (Nat.div idx 2) d val) r
      else ATab.split l (ATab.set r (Nat.div idx 2) d val)
    | _ =>
      if Nat.beq (Nat.mod idx 2) 0 then ATab.split (ATab.set ATab.empty (Nat.div idx 2) d val) ATab.empty
      else ATab.split ATab.empty (ATab.set ATab.empty (Nat.div idx 2) d val)
def ATab.get (t : ATab) (idx depth : Nat) : Action :=
  match depth, t with
  | 0, ATab.one a => a
  | Nat.succ d, ATab.split l r =>
    if Nat.beq (Nat.mod idx 2) 0 then ATab.get l (Nat.div idx 2) d
    else ATab.get r (Nat.div idx 2) d
  | _, _ => Action.branch
def readTopLeaves (br : BReader) (cnt idx : Nat) (tab : ATab) : ATab × BReader :=
  match cnt with
  | 0 => (tab, br)
  | Nat.succ cnt' =>
    let (kind, br1) := br.readBit
    if Nat.beq kind 0 then
      let (v, br2) := br1.readBits 20
      readTopLeaves br2 cnt' (Nat.add idx 1) (tab.set idx 11 (Action.leaf (Nat.mul v 2)))
    else
      let (kk, br2) := br1.readBits 4
      let (n, br3) := br2.readGenTerms kk 1 0
      readTopLeaves br3 cnt' (Nat.add idx 1) (tab.set idx 11 (Action.leaf (Nat.add (Nat.mul n 2) 1)))
def readMerges (br : BReader) (cnt idx : Nat) (tab : ATab) : ATab × BReader :=
  match cnt with
  | 0 => (tab, br)
  | Nat.succ cnt' =>
    let (a, br1) := br.readBits 11
    let (b, br2) := br1.readBits 11
    let act := Action.seq (tab.get a 11) (tab.get b 11)
    readMerges br2 cnt' (Nat.add idx 1) (tab.set idx 11 act)
def readHTreeStep (br : BReader) (tab : ATab) (fuel : Nat) : HTree × BReader :=
  match fuel with
  | 0 => (HTree.leaf Action.branch, br)
  | Nat.succ fuel' =>
    let (b, br1) := br.readBit
    if Nat.beq b 0 then
      let (l, br2) := readHTreeStep br1 tab fuel'
      let (r, br3) := readHTreeStep br2 tab fuel'
      (HTree.node l r, br3)
    else
      let (u, br2) := br1.readBits 11
      let act :=
        if Nat.beq u 0 then Action.branch
        else if Nat.beq u 1 then Action.escUnit
        else if Nat.beq u 2 then Action.escGen
        else tab.get (Nat.sub u 3) 11
      (HTree.leaf act, br2)
def buildGlobalHTree (chs : List (List Nat)) : HTree :=
  let br0 := BReader.ofChunks chs
  let (nL, br1) := br0.readBits 12
  let (tab1, br2) := readTopLeaves br1 nL 0 ATab.empty
  let (nM, br3) := br2.readBits 12
  let (tab2, br4) := readMerges br3 nM nL tab1
  (readHTreeStep br4 tab2 32).1
def decodeHuffAux (cur rem : Nat) (ws : List Nat) (chs : List (List Nat)) : HTree → Action × BReader
  | HTree.leaf act => (act, { cur := cur, rem := rem, ws := ws, chunks := chs })
  | HTree.node l r =>
    if Nat.beq rem 0 then
      let br' := BReader.refill { cur := 0, rem := 0, ws := ws, chunks := chs }
      if Nat.beq (Nat.mod br'.cur 2) 0 then
        decodeHuffAux (Nat.div br'.cur 2) (Nat.sub br'.rem 1) br'.ws br'.chunks l
      else
        decodeHuffAux (Nat.div br'.cur 2) (Nat.sub br'.rem 1) br'.ws br'.chunks r
    else
      if Nat.beq (Nat.mod cur 2) 0 then
        decodeHuffAux (Nat.div cur 2) (Nat.sub rem 1) ws chs l
      else
        decodeHuffAux (Nat.div cur 2) (Nat.sub rem 1) ws chs r
def decodeHuff (br : BReader) (ht : HTree) : Action × BReader :=
  decodeHuffAux br.cur br.rem br.ws br.chunks ht
def runAction (cfg : CertCfg) (stack : List (List Nat)) (br : BReader) : Action → Option (List (List Nat) × BReader)
  | Action.leaf f =>
    match stack with
    | [] => none
    | eqs :: rest => if checkFormula cfg eqs f then some (rest, br) else none
  | Action.seq a b =>
    match runAction cfg stack br a with
    | none => none
    | some (st1, br1) => runAction cfg st1 br1 b
  | Action.escUnit =>
    match stack with
    | [] => none
    | eqs :: rest =>
      let (v, br') := br.readBits 20
      if checkFormula cfg eqs (Nat.mul v 2) then some (rest, br') else none
  | Action.escGen =>
    match stack with
    | [] => none
    | eqs :: rest =>
      let (kk, br1) := br.readBits 4
      let (n, br2) := br1.readGenTerms kk 1 0
      if checkFormula cfg eqs (Nat.add (Nat.mul n 2) 1) then some (rest, br2) else none
  | Action.branch =>
    match stack with
    | [] => none
    | eqs :: rest =>
      let (code, br') := br.readBits 19
      let perm := decodeLehmer cfg.k code
      let newVecs := collectIntervals cfg true perm
      some (newVecs.map (fun v => v :: eqs) ++ rest, br')
def runInner (cfg : CertCfg) (ht : HTree) (fuel : Nat) (stack : List (List Nat)) (br : BReader) :
    Option (List (List Nat) × BReader) :=
  match fuel with
  | 0 => some (stack, br)
  | Nat.succ fuel' =>
    match stack with
    | [] => some ([], br)
    | _ =>
      let (act, br1) := decodeHuff br ht
      match runAction cfg stack br1 act with
      | none => none
      | some (st', br') => runInner cfg ht fuel' st' br'
def runOuter (cfg : CertCfg) (ht : HTree) (outer : Nat) (stack : List (List Nat)) (br : BReader) : Bool :=
  match outer with
  | 0 => stack.isEmpty
  | Nat.succ o' =>
    match stack with
    | [] => true
    | _ =>
      match runInner cfg ht 128 stack br with
      | none => false
      | some (st', br') => runOuter cfg ht o' st' br'
lemma nat_beq_self (n : Nat) : Nat.beq n n = true := by simp
lemma bpow_eq (n : Nat) : bpow n = 65536 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | m + 8 =>
      change Nat.mul 65536 (bpow (m + 8)) = 65536 ^ (m + 9)
      rw [Nat.mul_eq, ih]; ring
lemma pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => decide
    | m + 20 =>
      change Nat.mul 2 (pow2 (m + 20)) = 2 ^ (m + 21)
      rw [Nat.mul_eq, ih]; ring
lemma allOnes_eq (k : Nat) : allOnes k = ∑ i ∈ Finset.range k, 65536 ^ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allOnes, Nat.add_eq, ih, bpow_eq, Finset.sum_range_succ]
lemma sum_ind_bpow (k j : Nat) (hj : j < k) :
    ∑ i ∈ Finset.range k, (if i = j then 1 else 0) * 65536 ^ i = 65536 ^ j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h
def evalVec {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat) (v : Nat → Nat) : G :=
  ∑ i ∈ Finset.range k, (v i) • a i
lemma evalVec_zero {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat) :
    evalVec a k (fun _ => 0) = 0 := by simp [evalVec]
lemma evalVec_add {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat) (u v : Nat → Nat) :
    evalVec a k (fun i => u i + v i) = evalVec a k u + evalVec a k v := by
  simp only [evalVec, add_nsmul, Finset.sum_add_distrib]
lemma evalVec_smul {G : Type} [AddCommGroup G] (a : Nat → G) (k c : Nat) (v : Nat → Nat) :
    evalVec a k (fun i => c * v i) = c • evalVec a k v := by
  simp only [evalVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, mul_nsmul]
lemma evalVec_congr {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat) {u v : Nat → Nat}
    (h : ∀ i < k, u i = v i) : evalVec a k u = evalVec a k v := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]
lemma evalVec_ind {G : Type} [AddCommGroup G] (a : Nat → G) (k j : Nat) (hj : j < k) :
    evalVec a k (fun i => if i = j then 1 else 0) = a j := by
  unfold evalVec
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h
def IsZero01 {G : Type} [AddCommGroup G] (a : Nat → G) (k e : Nat) : Prop :=
  ∃ v : Nat → Nat, (∀ i < k, v i ≤ 1) ∧
    e = ∑ i ∈ Finset.range k, v i * 65536 ^ i ∧
    evalVec a k v = 0
lemma isZero01_zero {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat) : IsZero01 a k 0 :=
  ⟨fun _ => 0, fun _ _ => Nat.zero_le 1, by simp, evalVec_zero a k⟩
lemma isZero01_getEq {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat)
    {eqs : List Nat} (heqs : ∀ e ∈ eqs, IsZero01 a k e) (idx : Nat) :
    IsZero01 a k (getEq eqs idx) := by
  induction eqs generalizing idx with
  | nil => exact isZero01_zero a k
  | cons e rest ih =>
    cases idx with
    | zero => exact heqs e (List.mem_cons_self ..)
    | succ n => exact ih (fun x hx => heqs x (List.mem_cons_of_mem _ hx)) n
def bitAt (mask i : Nat) : Nat := (mask / 2 ^ i) % 2
lemma bitAt_le_one (mask i : Nat) : bitAt mask i ≤ 1 := by
  unfold bitAt; omega
lemma bitAt_zero (i : Nat) : bitAt 0 i = 0 := by simp [bitAt]
lemma bitAt_succ (mask i : Nat) : bitAt (mask / 2) i = bitAt mask (i + 1) := by
  simp only [bitAt, Nat.div_div_eq_div_mul, pow_succ']
def blockCoord (cfg : CertCfg) (b i : Nat) : Nat :=
  if cfg.m = 0 then
    if b < cfg.pos then if i = b + 2 then 1 else 0
    else if b = cfg.pos then if i = 0 ∨ i = 1 then 1 else 0
    else if i = b + 1 then 1 else 0
  else
    if i = 2 * cfg.m + b then 1 else 0
def segCoord (cfg : CertCfg) (u v i : Nat) : Nat :=
  ∑ b ∈ Finset.Icc u v, blockCoord cfg b i
structure ValidCfg {G : Type} [AddCommGroup G] (cfg : CertCfg) (a : Nat → G) : Prop where
  hk : cfg.k < 65536
  hzero : ∀ i < cfg.k, a i ≠ 0
  hinj : ∀ i < cfg.k, ∀ j < cfg.k, i ≠ j → a i ≠ a j
  hnoinv : ∀ i < cfg.k, ∀ j < cfg.k, i < j → isMatchedPair cfg.m i j = false → a i + a j ≠ 0
  hmatched : ∀ p < cfg.m, 2 * p + 1 < cfg.k ∧ a (2 * p) + a (2 * p + 1) = 0
  hmerge : cfg.m = 0 → ∀ j, 2 ≤ j → j < cfg.k → a 0 + a 1 ≠ a j
  hpos : cfg.m = 0 → cfg.pos + 1 < cfg.k
  hseg : ∀ u v, u ≤ v → v < lLen cfg → ¬(u = 0 ∧ v = lLen cfg - 1) →
    evalVec a cfg.k (segCoord cfg u v) ≠ 0
  hsum : if cfg.zs then ∑ i ∈ Finset.range cfg.k, a i = 0 else ∑ i ∈ Finset.range cfg.k, a i ≠ 0
  hnotseq : ∀ perm : List Nat, perm.length = cfg.k → perm.Nodup → (∀ x ∈ perm, x < cfg.k) →
    ∃ i j, i < j ∧ j ≤ cfg.k ∧ ¬(i = 0 ∧ j = cfg.k) ∧
      (((perm.map a).take j).drop i).sum = 0
lemma initPairs_valid {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) :
    ∀ n ≤ cfg.m, ∀ e ∈ initPairs n, IsZero01 a cfg.k e := by
  intro n
  induction n with
  | zero => intro _ _ h; simp [initPairs] at h
  | succ p ih =>
    intro hp e he
    simp only [initPairs, List.mem_cons] at he
    rcases he with rfl | hrest
    · obtain ⟨hlt, hpair⟩ := hcfg.hmatched p (by omega)
      refine ⟨fun i => if i = 2 * p ∨ i = 2 * p + 1 then 1 else 0,
        fun _ _ => by dsimp only; split_ifs <;> omega, ?_, ?_⟩
      · simp only [Nat.add_eq, Nat.mul_eq, bpow_eq]
        have hsp : ∑ i ∈ Finset.range cfg.k, (if i = 2 * p ∨ i = 2 * p + 1 then 1 else 0) * 65536 ^ i =
            (∑ i ∈ Finset.range cfg.k, (if i = 2 * p then 1 else 0) * 65536 ^ i) +
            (∑ i ∈ Finset.range cfg.k, (if i = 2 * p + 1 then 1 else 0) * 65536 ^ i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : i = 2 * p <;> by_cases h2 : i = 2 * p + 1 <;> simp [h1, h2]
        rw [hsp, sum_ind_bpow cfg.k (2 * p) (by omega), sum_ind_bpow cfg.k (2 * p + 1) hlt]
      · have hsp : evalVec a cfg.k (fun i => if i = 2 * p ∨ i = 2 * p + 1 then 1 else 0) =
            evalVec a cfg.k (fun i => if i = 2 * p then 1 else 0) +
            evalVec a cfg.k (fun i => if i = 2 * p + 1 then 1 else 0) := by
          rw [← evalVec_add]
          refine evalVec_congr a cfg.k fun i _ => ?_
          by_cases h1 : i = 2 * p <;> by_cases h2 : i = 2 * p + 1 <;> simp [h1, h2]
        rw [hsp, evalVec_ind a cfg.k (2 * p) (by omega), evalVec_ind a cfg.k (2 * p + 1) hlt]
        exact hpair
    · exact ih (by omega) e hrest
lemma initEqs_valid {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) : ∀ e ∈ initEqs cfg, IsZero01 a cfg.k e := by
  intro e he
  unfold initEqs at he
  rw [List.mem_append] at he
  rcases he with hzs | hpairs
  · split_ifs at hzs with h
    · simp only [List.mem_singleton] at hzs
      subst hzs
      refine ⟨fun _ => 1, fun _ _ => le_rfl, by rw [allOnes_eq]; simp, ?_⟩
      have hs := hcfg.hsum; simp only [h, ↓reduceIte] at hs
      simpa [evalVec] using hs
    · simp at hzs
  · rw [List.mem_reverse] at hpairs
    exact initPairs_valid hcfg cfg.m le_rfl e hpairs
lemma evalUnit_sound {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat) :
    ∀ (eqs : List Nat), (∀ e ∈ eqs, IsZero01 a k e) →
    ∀ (pm nm pAcc nAcc pW nW : Nat) (wP wN : Nat → Nat),
      (∀ i < k, wP i ≤ pW) → (∀ i < k, wN i ≤ nW) →
      pAcc = ∑ i ∈ Finset.range k, wP i * 65536 ^ i →
      nAcc = ∑ i ∈ Finset.range k, wN i * 65536 ^ i →
      evalVec a k wP = 0 → evalVec a k wN = 0 →
      let r := evalUnit pm nm pAcc nAcc pW nW eqs
      ∃ wP' wN' : Nat → Nat,
        (∀ i < k, wP' i ≤ r.2.2.1) ∧ (∀ i < k, wN' i ≤ r.2.2.2) ∧
        r.1 = ∑ i ∈ Finset.range k, wP' i * 65536 ^ i ∧
        r.2.1 = ∑ i ∈ Finset.range k, wN' i * 65536 ^ i ∧
        evalVec a k wP' = 0 ∧ evalVec a k wN' = 0 := by
  intro eqs
  induction eqs with
  | nil =>
    intro _ pm nm pAcc nAcc pW nW wP wN hwP hwN hpA hnA hzP hzN
    exact ⟨wP, wN, hwP, hwN, hpA, hnA, hzP, hzN⟩
  | cons e rest ih =>
    intro heqs pm nm pAcc nAcc pW nW wP wN hwP hwN hpA hnA hzP hzN
    unfold evalUnit
    dsimp only
    by_cases hstop : (Nat.beq pm 0 && Nat.beq nm 0) = true
    · rw [if_pos hstop]
      exact ⟨wP, wN, hwP, hwN, hpA, hnA, hzP, hzN⟩
    · rw [if_neg hstop]
      rcases heqs e (List.mem_cons_self ..) with ⟨ve, hve, heq_e, hze⟩
      have hrest : ∀ x ∈ rest, IsZero01 a k x := fun x hx => heqs x (List.mem_cons_of_mem _ hx)
      set pBit := Nat.mod pm 2
      set nBit := Nat.mod nm 2
      have hpBit : pBit = 0 ∨ pBit = 1 := by change pm % 2 = 0 ∨ pm % 2 = 1; omega
      have hnBit : nBit = 0 ∨ nBit = 1 := by change nm % 2 = 0 ∨ nm % 2 = 1; omega
      let wP1 := fun i => wP i + pBit * ve i
      let wN1 := fun i => wN i + nBit * ve i
      have hpA1 : (if Nat.beq pBit 1 then Nat.add pAcc e else pAcc) =
          ∑ i ∈ Finset.range k, wP1 i * 65536 ^ i := by
        rcases hpBit with h0 | h1
        · rw [h0]; simp only [Nat.beq, Bool.false_eq_true, ↓reduceIte, wP1, h0, zero_mul, add_zero, hpA]
        · rw [h1]; simp only [nat_beq_self, ↓reduceIte, Nat.add_eq, wP1, h1, one_mul, hpA, heq_e,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      have hnA1 : (if Nat.beq nBit 1 then Nat.add nAcc e else nAcc) =
          ∑ i ∈ Finset.range k, wN1 i * 65536 ^ i := by
        rcases hnBit with h0 | h1
        · rw [h0]; simp only [Nat.beq, Bool.false_eq_true, ↓reduceIte, wN1, h0, zero_mul, add_zero, hnA]
        · rw [h1]; simp only [nat_beq_self, ↓reduceIte, Nat.add_eq, wN1, h1, one_mul, hnA, heq_e,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      exact ih hrest (Nat.div pm 2) (Nat.div nm 2)
        (if Nat.beq pBit 1 then Nat.add pAcc e else pAcc)
        (if Nat.beq nBit 1 then Nat.add nAcc e else nAcc)
        (Nat.add pW pBit) (Nat.add nW nBit) wP1 wN1
        (fun i hi => by dsimp only [wP1]; simp only [Nat.add_eq]; have := hwP i hi; have := hve i hi; nlinarith)
        (fun i hi => by dsimp only [wN1]; simp only [Nat.add_eq]; have := hwN i hi; have := hve i hi; nlinarith)
        hpA1 hnA1
        (by dsimp only [wP1]; rw [evalVec_add, evalVec_smul, hzP, hze, smul_zero, add_zero])
        (by dsimp only [wN1]; rw [evalVec_add, evalVec_smul, hzN, hze, smul_zero, add_zero])
lemma evalGen_sound {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat)
    {eqs : List Nat} (heqs : ∀ e ∈ eqs, IsZero01 a k e) :
    ∀ (fuel rem pAcc nAcc pW nW : Nat) (wP wN : Nat → Nat),
      (∀ i < k, wP i ≤ pW) → (∀ i < k, wN i ≤ nW) →
      pAcc = ∑ i ∈ Finset.range k, wP i * 65536 ^ i →
      nAcc = ∑ i ∈ Finset.range k, wN i * 65536 ^ i →
      evalVec a k wP = 0 → evalVec a k wN = 0 →
      let r := evalGen eqs rem fuel pAcc nAcc pW nW
      ∃ wP' wN' : Nat → Nat,
        (∀ i < k, wP' i ≤ r.2.2.1) ∧ (∀ i < k, wN' i ≤ r.2.2.2) ∧
        r.1 = ∑ i ∈ Finset.range k, wP' i * 65536 ^ i ∧
        r.2.1 = ∑ i ∈ Finset.range k, wN' i * 65536 ^ i ∧
        evalVec a k wP' = 0 ∧ evalVec a k wN' = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem pAcc nAcc pW nW wP wN hwP hwN hpA hnA hzP hzN
    exact ⟨wP, wN, hwP, hwN, hpA, hnA, hzP, hzN⟩
  | succ fuel' ih =>
    intro rem pAcc nAcc pW nW wP wN hwP hwN hpA hnA hzP hzN
    unfold evalGen; dsimp only
    split_ifs with hstop hodd
    · exact ⟨wP, wN, hwP, hwN, hpA, hnA, hzP, hzN⟩
    · rcases isZero01_getEq a k heqs (Nat.mod rem 16) with ⟨ve, hve, heq_e, hze⟩
      set c := Nat.div (Nat.add (Nat.mod (Nat.div rem 16) 64) 1) 2
      refine ih (Nat.div rem 1024) (Nat.add pAcc (Nat.mul c (getEq eqs (Nat.mod rem 16))))
        nAcc (Nat.add pW c) nW (fun i => wP i + c * ve i) wN
        (fun i hi => by simp only [Nat.add_eq]; have := hwP i hi; have := hve i hi; nlinarith)
        hwN ?_ hnA ?_ hzN
      · simp only [Nat.add_eq, Nat.mul_eq]
        rw [hpA, heq_e, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [evalVec_add, evalVec_smul, hzP, hze, smul_zero, add_zero]
    · rcases isZero01_getEq a k heqs (Nat.mod rem 16) with ⟨ve, hve, heq_e, hze⟩
      set c := Nat.div (Nat.mod (Nat.div rem 16) 64) 2
      refine ih (Nat.div rem 1024) pAcc (Nat.add nAcc (Nat.mul c (getEq eqs (Nat.mod rem 16))))
        pW (Nat.add nW c) wP (fun i => wN i + c * ve i)
        hwP (fun i hi => by simp only [Nat.add_eq]; have := hwN i hi; have := hve i hi; nlinarith)
        hpA ?_ hzP ?_
      · simp only [Nat.add_eq, Nat.mul_eq]
        rw [hnA, heq_e, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [evalVec_add, evalVec_smul, hzN, hze, smul_zero, add_zero]
lemma sum_base65536_mod (k : Nat) (w : Nat → Nat) (hw : ∀ i < k + 1, w i < 65536) :
    (∑ i ∈ Finset.range (k + 1), w i * 65536 ^ i) % 65536 = w 0 ∧
    (∑ i ∈ Finset.range (k + 1), w i * 65536 ^ i) / 65536 =
      ∑ i ∈ Finset.range k, w (i + 1) * 65536 ^ i := by
  have hsplit : ∑ i ∈ Finset.range (k + 1), w i * 65536 ^ i =
      w 0 + 65536 * ∑ i ∈ Finset.range k, w (i + 1) * 65536 ^ i := by
    rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']; ring
  have hw0 : w 0 < 65536 := hw 0 (Nat.zero_lt_succ k)
  rw [hsplit]
  exact ⟨by omega, by omega⟩
lemma extractDiff_sound_aux :
    ∀ (rem : Nat) (wP wN : Nat → Nat) (pA nA pm nm j pmOut nmOut : Nat),
      (∀ i < rem, wP i < 65536) → (∀ i < rem, wN i < 65536) →
      pA = ∑ i ∈ Finset.range rem, wP i * 65536 ^ i →
      nA = ∑ i ∈ Finset.range rem, wN i * 65536 ^ i →
      pm < 2 ^ j → nm < 2 ^ j →
      extractDiff rem pA nA pm nm (2 ^ j) = some (pmOut, nmOut) →
      pmOut < 2 ^ (j + rem) ∧ nmOut < 2 ^ (j + rem) ∧
      (∀ t < j, bitAt pmOut t = bitAt pm t ∧ bitAt nmOut t = bitAt nm t) ∧
      (∀ i < rem,
        wP i + bitAt nmOut (j + i) = wN i + bitAt pmOut (j + i) ∧
        (bitAt pmOut (j + i) = 0 ∨ bitAt nmOut (j + i) = 0)) := by
  intro rem
  induction rem with
  | zero =>
    intro wP wN pA nA pm nm j pmOut nmOut _ _ _ _ hpm hnm hok
    unfold extractDiff at hok
    split_ifs at hok with heq
    · simp only [Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨by simpa using hpm, by simpa using hnm, fun _ _ => ⟨rfl, rfl⟩, fun i hi => by omega⟩
  | succ rem' ih =>
    intro wP wN pA nA pm nm j pmOut nmOut hwP hwN hpA hnA hpm hnm hok
    have hp_md := sum_base65536_mod rem' wP hwP
    have hn_md := sum_base65536_mod rem' wN hwN
    rw [← hpA] at hp_md
    rw [← hnA] at hn_md
    have hpow : Nat.mul (2 ^ j) 2 = 2 ^ (j + 1) := by rw [Nat.mul_eq, pow_succ]
    have hbit_add : ∀ (x : Nat), x < 2 ^ j →
        x + 2 ^ j < 2 ^ (j + 1) ∧
        bitAt (x + 2 ^ j) j = 1 ∧
        (∀ t < j, bitAt (x + 2 ^ j) t = bitAt x t) := by
      intro x hx
      refine ⟨by rw [pow_succ]; omega, ?_, ?_⟩
      · unfold bitAt; rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hx]
      · intro t ht
        unfold bitAt
        have hdvd : 2 ^ (t + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 ht
        rcases hdvd with ⟨q, hq⟩
        have hq2 : 2 ^ j = 2 ^ t * (2 * q) := by rw [hq, pow_succ]; ring
        rw [hq2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
        omega
    have hbit_same : ∀ (x : Nat), x < 2 ^ j → x < 2 ^ (j + 1) ∧ bitAt x j = 0 := by
      intro x hx
      exact ⟨by rw [pow_succ]; omega, by unfold bitAt; rw [Nat.div_eq_of_lt hx]⟩
    unfold extractDiff at hok
    dsimp only at hok
    have hpi : Nat.mod pA 65536 = wP 0 := hp_md.1
    have hni : Nat.mod nA 65536 = wN 0 := hn_md.1
    have hpd : Nat.div pA 65536 = ∑ i ∈ Finset.range rem', wP (i + 1) * 65536 ^ i := hp_md.2
    have hnd : Nat.div nA 65536 = ∑ i ∈ Finset.range rem', wN (i + 1) * 65536 ^ i := hn_md.2
    rw [hpi, hni, hpow] at hok
    split_ifs at hok with h1 h2 h3
    · have hw0 : wP 0 = wN 0 := Nat.eq_of_beq_eq_true h1
      obtain ⟨hpo, hno, hpre, hrest⟩ := ih (fun i => wP (i + 1)) (fun i => wN (i + 1))
        (Nat.div pA 65536) (Nat.div nA 65536) pm nm (j + 1) pmOut nmOut
        (fun i hi => hwP (i + 1) (by omega)) (fun i hi => hwN (i + 1) (by omega))
        hpd hnd (hbit_same pm hpm).1 (hbit_same nm hnm).1 hok
      refine ⟨by rwa [show j + (rem' + 1) = j + 1 + rem' by omega],
        by rwa [show j + (rem' + 1) = j + 1 + rem' by omega],
        fun t ht => hpre t (by omega), ?_⟩
      intro i hi
      cases i with
      | zero =>
        obtain ⟨hbp, hbn⟩ := hpre j (by omega)
        rw [add_zero, hbp, hbn, (hbit_same pm hpm).2, (hbit_same nm hnm).2, hw0]
        exact ⟨rfl, Or.inl rfl⟩
      | succ i' =>
        simpa only [show j + (i' + 1) = j + 1 + i' by omega] using hrest i' (by omega)
    · have hw0 : wP 0 = wN 0 + 1 := by simpa [Nat.add_eq] using Nat.eq_of_beq_eq_true h2
      have hpa := hbit_add pm hpm
      rw [Nat.add_eq] at hok
      obtain ⟨hpo, hno, hpre, hrest⟩ := ih (fun i => wP (i + 1)) (fun i => wN (i + 1))
        (Nat.div pA 65536) (Nat.div nA 65536) (pm + 2 ^ j) nm (j + 1) pmOut nmOut
        (fun i hi => hwP (i + 1) (by omega)) (fun i hi => hwN (i + 1) (by omega))
        hpd hnd hpa.1 (hbit_same nm hnm).1 hok
      refine ⟨by rwa [show j + (rem' + 1) = j + 1 + rem' by omega],
        by rwa [show j + (rem' + 1) = j + 1 + rem' by omega],
        fun t ht => ⟨(hpre t (by omega)).1.trans (hpa.2.2 t ht), (hpre t (by omega)).2⟩, ?_⟩
      intro i hi
      cases i with
      | zero =>
        obtain ⟨hbp, hbn⟩ := hpre j (by omega)
        rw [add_zero, hbp, hbn, hpa.2.1, (hbit_same nm hnm).2, hw0]
        exact ⟨by omega, Or.inr rfl⟩
      | succ i' =>
        simpa only [show j + (i' + 1) = j + 1 + i' by omega] using hrest i' (by omega)
    · have hw0 : wN 0 = wP 0 + 1 := by simpa [Nat.add_eq] using Nat.eq_of_beq_eq_true h3
      have hna := hbit_add nm hnm
      rw [Nat.add_eq] at hok
      obtain ⟨hpo, hno, hpre, hrest⟩ := ih (fun i => wP (i + 1)) (fun i => wN (i + 1))
        (Nat.div pA 65536) (Nat.div nA 65536) pm (nm + 2 ^ j) (j + 1) pmOut nmOut
        (fun i hi => hwP (i + 1) (by omega)) (fun i hi => hwN (i + 1) (by omega))
        hpd hnd (hbit_same pm hpm).1 hna.1 hok
      refine ⟨by rwa [show j + (rem' + 1) = j + 1 + rem' by omega],
        by rwa [show j + (rem' + 1) = j + 1 + rem' by omega],
        fun t ht => ⟨(hpre t (by omega)).1, (hpre t (by omega)).2.trans (hna.2.2 t ht)⟩, ?_⟩
      intro i hi
      cases i with
      | zero =>
        obtain ⟨hbp, hbn⟩ := hpre j (by omega)
        rw [add_zero, hbp, hbn, (hbit_same pm hpm).2, hna.2.1, hw0]
        exact ⟨by omega, Or.inl rfl⟩
      | succ i' =>
        simpa only [show j + (i' + 1) = j + 1 + i' by omega] using hrest i' (by omega)
lemma extractDiff_sound {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat)
    {pAcc nAcc pm nm : Nat} {wP wN : Nat → Nat}
    (hwP : ∀ i < k, wP i < 65536) (hwN : ∀ i < k, wN i < 65536)
    (hpA : pAcc = ∑ i ∈ Finset.range k, wP i * 65536 ^ i)
    (hnA : nAcc = ∑ i ∈ Finset.range k, wN i * 65536 ^ i)
    (hzP : evalVec a k wP = 0) (hzN : evalVec a k wN = 0)
    (hok : extractDiff k pAcc nAcc 0 0 1 = some (pm, nm)) :
    pm < 2 ^ k ∧ nm < 2 ^ k ∧
    (∀ i < k, bitAt pm i = 0 ∨ bitAt nm i = 0) ∧
    evalVec a k (bitAt pm) = evalVec a k (bitAt nm) := by
  obtain ⟨hpm, hnm, _, hcoord⟩ :=
    extractDiff_sound_aux k wP wN pAcc nAcc 0 0 0 pm nm hwP hwN hpA hnA (by norm_num) (by norm_num) hok
  simp only [zero_add] at hpm hnm hcoord
  refine ⟨hpm, hnm, fun i hi => (hcoord i hi).2, ?_⟩
  have heq : evalVec a k (fun i => wP i + bitAt nm i) = evalVec a k (fun i => wN i + bitAt pm i) :=
    evalVec_congr a k fun i hi => (hcoord i hi).1
  rw [evalVec_add, evalVec_add, hzP, hzN, zero_add, zero_add] at heq
  exact heq.symm
def maskSet (k mask : Nat) : Finset Nat :=
  (Finset.range k).filter fun i => bitAt mask i = 1
lemma evalVec_bitAt {G : Type} [AddCommGroup G] (a : Nat → G) (k mask : Nat) :
    evalVec a k (bitAt mask) = ∑ i ∈ maskSet k mask, a i := by
  unfold evalVec maskSet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : bitAt mask i = 0 ∨ bitAt mask i = 1 := by unfold bitAt; omega
  rcases hb with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp
lemma image_filter_bitAt_succ (rem' mask i : Nat) :
    ((Finset.range (rem' + 1)).filter fun t => bitAt mask t = 1).image (fun t => i + t) =
      if mask % 2 = 1 then
        insert i (((Finset.range rem').filter fun t => bitAt (mask / 2) t = 1).image (fun t => (i + 1) + t))
      else
        ((Finset.range rem').filter fun t => bitAt (mask / 2) t = 1).image (fun t => (i + 1) + t) := by
  ext x
  split_ifs with h0
  · rw [Finset.mem_insert, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      cases t with
      | zero => left; omega
      | succ t' =>
        right; refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [bitAt_succ]; exact ht.2
    · rintro (rfl | ⟨t', ht', rfl⟩)
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by unfold bitAt; simpa using h0⟩, by omega⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at ht'
        exact ⟨t' + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [← bitAt_succ]; exact ht'.2⟩, by omega⟩
  · rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      cases t with
      | zero => exfalso; have hbt := ht.2; unfold bitAt at hbt; simp at hbt; exact h0 hbt
      | succ t' =>
        refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [bitAt_succ]; exact ht.2
    · rintro ⟨t', ht', rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at ht'
      exact ⟨t' + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [← bitAt_succ]; exact ht'.2⟩, by omega⟩
lemma maskStats_spec_aux :
    ∀ (rem mask i cnt lo hi : Nat),
      (cnt = 0 ∨ (lo < i ∧ hi < i)) →
      let S := ((Finset.range rem).filter fun t => bitAt mask t = 1).image (fun t => i + t)
      let r := maskStats rem mask i cnt lo hi
      r.1 = cnt + S.card ∧
      (∀ x ∈ S, (cnt = 0 → r.2.1 ≤ x) ∧ x ≤ r.2.2) ∧
      (cnt = 0 → S.Nonempty → r.2.1 ∈ S) ∧
      (S.Nonempty → r.2.2 ∈ S) ∧
      (cnt ≠ 0 → r.2.1 = lo) ∧
      (S = ∅ → r.2.2 = hi) := by
  intro rem
  induction rem with
  | zero =>
    intro mask i cnt lo hi _
    refine ⟨by simp [maskStats], by simp, by simp, by simp, fun _ => rfl, fun _ => rfl⟩
  | succ rem' ih =>
    intro mask i cnt lo hi hprev
    let S' := ((Finset.range rem').filter fun t => bitAt (mask / 2) t = 1).image (fun t => (i + 1) + t)
    have hS_eq := image_filter_bitAt_succ rem' mask i
    have hi_not_S' : i ∉ S' := by
      intro h; rcases Finset.mem_image.mp h with ⟨t, _, ht⟩; omega
    have hS'_gt : ∀ x ∈ S', i < x := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; omega
    unfold maskStats; dsimp only
    have hdiv2 : Nat.div mask 2 = mask / 2 := rfl
    simp only [hdiv2, Nat.add_eq]
    by_cases h0 : mask % 2 = 1
    · have hbeq : Nat.beq (Nat.mod mask 2) 1 = true := by change Nat.beq (mask % 2) 1 = true; rw [h0]; rfl
      rw [if_pos hbeq]
      rw [if_pos h0] at hS_eq
      have hcnt' : cnt + 1 ≠ 0 := by omega
      have hlo_lt : (if Nat.beq cnt 0 then i else lo) < i + 1 := by
        split_ifs with hc
        · omega
        · have hc0 : cnt ≠ 0 := fun h => hc (by rw [h]; rfl)
          rcases hprev with h | ⟨hl, _⟩
          · exact absurd h hc0
          · omega
      obtain ⟨hcard, hbd, _, hmax_mem, hlo_eq, hhi_emp⟩ :=
        ih (mask / 2) (i + 1) (cnt + 1) (if Nat.beq cnt 0 then i else lo) i (Or.inr ⟨hlo_lt, by omega⟩)
      rw [hS_eq]
      have hlo_val : (maskStats rem' (mask / 2) (i + 1) (cnt + 1) (if cnt.beq 0 = true then i else lo) i).2.1 =
          if cnt = 0 then i else lo := by
        rw [hlo_eq hcnt']
        by_cases hc : cnt = 0
        · subst hc; simp
        · have hcf : Nat.beq cnt 0 = false := by cases cnt with | zero => exact absurd rfl hc | succ _ => rfl
          simp [hc, hcf]
      refine ⟨by rw [Finset.card_insert_of_notMem hi_not_S']; change _ = cnt + ((Finset.image _ _).card + 1); rw [hcard]; omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · refine ⟨fun hc => by rw [hlo_val, if_pos hc], ?_⟩
          by_cases he : S' = ∅
          · rw [hhi_emp he]
          · exact le_of_lt (hS'_gt _ (hmax_mem (Finset.nonempty_iff_ne_empty.mpr he)))
        · refine ⟨fun hc => by rw [hlo_val, if_pos hc]; exact le_of_lt (hS'_gt x hx'), (hbd x hx').2⟩
      · intro hc _; rw [hlo_val, if_pos hc]; exact Finset.mem_insert_self i S'
      · intro _
        by_cases he : S' = ∅
        · rw [hhi_emp he]; exact Finset.mem_insert_self i S'
        · exact Finset.mem_insert_of_mem (hmax_mem (Finset.nonempty_iff_ne_empty.mpr he))
      · intro hc; rw [hlo_val, if_neg hc]
      · intro he; exact absurd (Finset.insert_ne_empty i S') (by rw [he]; simp)
    · have hbeq : Nat.beq (Nat.mod mask 2) 1 = false := by
        change Nat.beq (mask % 2) 1 = false
        have : mask % 2 = 0 := by omega
        rw [this]; rfl
      rw [if_neg (by simp [hbeq])]
      rw [if_neg h0] at hS_eq
      rw [hS_eq]
      exact ih (mask / 2) (i + 1) cnt lo hi (by rcases hprev with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨by omega, by omega⟩)
lemma maskStats_spec (k mask : Nat) :
    let S := maskSet k mask
    let r := maskStats k mask 0 0 0 0
    r.1 = S.card ∧
    (S.Nonempty → r.2.1 ∈ S ∧ r.2.2 ∈ S ∧ ∀ x ∈ S, r.2.1 ≤ x ∧ x ≤ r.2.2) := by
  have h := maskStats_spec_aux k mask 0 0 0 0 (Or.inl rfl)
  have hS : ((Finset.range k).filter fun t => bitAt mask t = 1).image (fun t => 0 + t) = maskSet k mask := by
    ext x; simp [maskSet]
  rw [hS] at h
  refine ⟨by simpa using h.1, fun hne => ⟨h.2.2.1 rfl hne, h.2.2.2.1 hne, fun x hx => ⟨(h.2.1 x hx).1 rfl, (h.2.1 x hx).2⟩⟩⟩
lemma maskBlockRange0_spec_aux (pos : Nat) :
    ∀ (rem mask i mn mx : Nat),
      let S := ((Finset.range rem).filter fun t => bitAt mask t = 1).image (fun t => i + t)
      let r := maskBlockRange0 pos rem mask i mn mx
      (∀ x ∈ S, r.1 ≤ blockIdx0 pos x ∧ blockIdx0 pos x ≤ r.2) ∧
      (r.1 ≤ mn) ∧ (mx ≤ r.2) ∧
      (r.1 = mn ∨ ∃ x ∈ S, blockIdx0 pos x = r.1) ∧
      (r.2 = mx ∨ ∃ x ∈ S, blockIdx0 pos x = r.2) := by
  intro rem
  induction rem with
  | zero =>
    intro mask i mn mx
    exact ⟨by simp [maskBlockRange0], le_rfl, le_rfl, Or.inl rfl, Or.inl rfl⟩
  | succ rem' ih =>
    intro mask i mn mx
    let S' := ((Finset.range rem').filter fun t => bitAt (mask / 2) t = 1).image (fun t => (i + 1) + t)
    have hS_eq := image_filter_bitAt_succ rem' mask i
    unfold maskBlockRange0; dsimp only
    have hdiv2 : Nat.div mask 2 = mask / 2 := rfl
    simp only [hdiv2, Nat.add_eq]
    by_cases h0 : mask % 2 = 1
    · have hbeq : Nat.beq (Nat.mod mask 2) 1 = true := by change Nat.beq (mask % 2) 1 = true; rw [h0]; rfl
      rw [if_pos hbeq]
      rw [if_pos h0] at hS_eq
      set bi := blockIdx0 pos i
      set mn' := if Nat.ble bi mn then bi else mn
      set mx' := if Nat.ble mx bi then bi else mx
      have hmn'_le : mn' ≤ mn ∧ mn' ≤ bi := by
        dsimp only [mn']; split_ifs with h
        · exact ⟨Nat.le_of_ble_eq_true h, le_rfl⟩
        · have : mn < bi := by by_contra hc; exact h (Nat.ble_eq_true_of_le (by omega))
          exact ⟨le_rfl, le_of_lt this⟩
      have hmx'_ge : mx ≤ mx' ∧ bi ≤ mx' := by
        dsimp only [mx']; split_ifs with h
        · exact ⟨Nat.le_of_ble_eq_true h, le_rfl⟩
        · have : bi < mx := by by_contra hc; exact h (Nat.ble_eq_true_of_le (by omega))
          exact ⟨le_rfl, le_of_lt this⟩
      obtain ⟨hbd, h1, h2, h3, h4⟩ := ih (mask / 2) (i + 1) mn' mx'
      rw [hS_eq]
      refine ⟨?_, le_trans h1 hmn'_le.1, le_trans hmx'_ge.1 h2, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨le_trans h1 hmn'_le.2, le_trans hmx'_ge.2 h2⟩
        · exact hbd x hx'
      · rcases h3 with h3' | ⟨x, hx, hxe⟩
        · by_cases hb : Nat.ble bi mn = true
          · have hmn_eq : mn' = bi := if_pos hb
            right; exact ⟨i, Finset.mem_insert_self i S', (h3'.trans hmn_eq).symm⟩
          · have hmn_eq : mn' = mn := if_neg hb
            left; exact h3'.trans hmn_eq
        · right; exact ⟨x, Finset.mem_insert_of_mem hx, hxe⟩
      · rcases h4 with h4' | ⟨x, hx, hxe⟩
        · by_cases hb : Nat.ble mx bi = true
          · have hmx_eq : mx' = bi := if_pos hb
            right; exact ⟨i, Finset.mem_insert_self i S', (h4'.trans hmx_eq).symm⟩
          · have hmx_eq : mx' = mx := if_neg hb
            left; exact h4'.trans hmx_eq
        · right; exact ⟨x, Finset.mem_insert_of_mem hx, hxe⟩
    · have hbeq : Nat.beq (Nat.mod mask 2) 1 = false := by
        change Nat.beq (mask % 2) 1 = false
        have : mask % 2 = 0 := by omega
        rw [this]; rfl
      rw [if_neg (by simp [hbeq])]
      rw [if_neg h0] at hS_eq
      rw [hS_eq]
      exact ih (mask / 2) (i + 1) mn mx
lemma maskBlockRange0_spec (pos k mask : Nat) (hk : k ≤ 99) (hpos : pos < 99) (hne : (maskSet k mask).Nonempty) :
    let S := maskSet k mask
    let r := maskBlockRange0 pos k mask 0 99 0
    (∀ x ∈ S, r.1 ≤ blockIdx0 pos x ∧ blockIdx0 pos x ≤ r.2) ∧
    (∃ x ∈ S, blockIdx0 pos x = r.1) ∧
    (∃ x ∈ S, blockIdx0 pos x = r.2) := by
  have h := maskBlockRange0_spec_aux pos k mask 0 99 0
  have hS : ((Finset.range k).filter fun t => bitAt mask t = 1).image (fun t => 0 + t) = maskSet k mask := by
    ext x; simp [maskSet]
  rw [hS] at h
  rcases h with ⟨hbd, _, _, h3, h4⟩
  refine ⟨hbd, ?_, ?_⟩
  · rcases h3 with h99 | hex
    · exfalso
      rcases hne with ⟨x, hx⟩
      have hxlt : x < k := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hle := (hbd x hx).1
      rw [h99] at hle
      have hbi : blockIdx0 pos x < 99 := by
        unfold blockIdx0; split_ifs
        · omega
        · simp only [Nat.sub_eq]; omega
        · simp only [Nat.sub_eq]; omega
      omega
    · exact hex
  · rcases h4 with h0 | hex
    · rcases hne with ⟨x, hx⟩
      have hge := (hbd x hx).2
      rw [h0] at hge
      exact ⟨x, hx, by omega⟩
    · exact hex
lemma finset_eq_pair_of_card_two {S : Finset Nat} {lo hi : Nat}
    (hcard : S.card = 2) (hlo : lo ∈ S) (hhi : hi ∈ S) (hbd : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi) :
    lo < hi ∧ S = {lo, hi} := by
  have hlt : lo < hi := by
    by_contra hle
    have heq : lo = hi := le_antisymm (hbd hi hhi).1 (not_lt.mp hle)
    have hsub : S ⊆ {lo} := fun x hx => Finset.mem_singleton.mpr (by have := hbd x hx; omega)
    have := Finset.card_le_card hsub
    simp at this; omega
  have hsub : ({lo, hi} : Finset Nat) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair_card : ({lo, hi} : Finset Nat).card = 2 := Finset.card_pair (ne_of_lt hlt)
  exact ⟨hlt, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
lemma isForbMask_sound {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) {mask : Nat}
    (hok : isForbMask cfg mask = true) :
    evalVec a cfg.k (bitAt mask) ≠ 0 := by
  rw [evalVec_bitAt]
  set S := maskSet cfg.k mask
  have hsub_range : S ⊆ Finset.range cfg.k := Finset.filter_subset _ _
  have hst := maskStats_spec cfg.k mask
  set cnt := (maskStats cfg.k mask 0 0 0 0).1
  set lo := (maskStats cfg.k mask 0 0 0 0).2.1
  set hi := (maskStats cfg.k mask 0 0 0 0).2.2
  have hcnt_eq : cnt = S.card := hst.1
  unfold isForbMask at hok
  dsimp only at hok
  by_cases hm0 : Nat.beq mask 0 = true
  · rw [if_pos hm0] at hok; simp at hok
  rw [if_neg hm0] at hok
  by_cases hc1 : Nat.beq cnt 1 = true
  · have h1 : S.card = 1 := by rw [← hcnt_eq]; exact Nat.eq_of_beq_eq_true hc1
    rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
    have hxlt : x < cfg.k := Finset.mem_range.mp (hsub_range (by rw [hx]; simp))
    rw [hx, Finset.sum_singleton]
    exact hcfg.hzero x hxlt
  rw [if_neg hc1] at hok
  by_cases hc2 : (Nat.beq cnt 2 && !isMatchedPair cfg.m lo hi) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc2
    have h2 : S.card = 2 := by rw [← hcnt_eq]; exact Nat.eq_of_beq_eq_true hc2.1
    obtain ⟨hlo, hhi, hbd⟩ := hst.2 (Finset.card_pos.mp (by omega))
    obtain ⟨hlt, hSeq⟩ := finset_eq_pair_of_card_two h2 hlo hhi hbd
    have hlo_lt : lo < cfg.k := Finset.mem_range.mp (hsub_range hlo)
    have hhi_lt : hi < cfg.k := Finset.mem_range.mp (hsub_range hhi)
    rw [hSeq, Finset.sum_pair (ne_of_lt hlt)]
    exact hcfg.hnoinv lo hlo_lt hi hhi_lt hlt hc2.2
  rw [if_neg hc2] at hok
  by_cases hfull : (!cfg.zs && Nat.beq cnt cfg.k) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfull
    have hk_eq : S.card = cfg.k := by rw [← hcnt_eq]; exact Nat.eq_of_beq_eq_true hfull.2
    have hSeq : S = Finset.range cfg.k :=
      Finset.eq_of_subset_of_card_le hsub_range (by rw [Finset.card_range, hk_eq])
    rw [hSeq]
    have hs := hcfg.hsum; simp only [hfull.1, Bool.false_eq_true, ↓reduceIte] at hs
    exact hs
  rw [if_neg hfull] at hok
  by_cases hzs1 : (cfg.zs && Nat.beq cnt (Nat.sub cfg.k 1)) = true
  · simp only [Bool.and_eq_true] at hzs1
    have hcard : S.card = cfg.k - 1 := by
      rw [← hcnt_eq]; simpa [Nat.sub_eq] using Nat.eq_of_beq_eq_true hzs1.2
    have hdiff_card : (Finset.range cfg.k \ S).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_range, Finset.card_range, hcard]; omega
    rcases Finset.card_eq_one.mp hdiff_card with ⟨z, hz_eq⟩
    have hz_mem : z ∈ Finset.range cfg.k \ S := by rw [hz_eq]; simp
    have hz_lt : z < cfg.k := Finset.mem_range.mp (Finset.mem_sdiff.mp hz_mem).1
    have hz_not : z ∉ S := (Finset.mem_sdiff.mp hz_mem).2
    have hunion : Finset.range cfg.k = insert z S := by
      ext x; simp only [Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxs : x ∈ S
        · exact Or.inr hxs
        · left
          have : x ∈ Finset.range cfg.k \ S := Finset.mem_sdiff.mpr ⟨hx, hxs⟩
          rw [hz_eq, Finset.mem_singleton] at this; exact this
      · rintro (rfl | hxs)
        · exact Finset.mem_range.mpr hz_lt
        · exact hsub_range hxs
    intro hsum0
    have htot := hcfg.hsum; simp only [hzs1.1, ↓reduceIte] at htot
    rw [hunion, Finset.sum_insert hz_not, hsum0, add_zero] at htot
    exact hcfg.hzero z hz_lt htot
  rw [if_neg hzs1] at hok
  by_cases hcm0 : Nat.beq cfg.m 0 = true
  · rw [if_pos hcm0] at hok
    have hm_zero : cfg.m = 0 := Nat.eq_of_beq_eq_true hcm0
    have hp_lt : cfg.pos + 1 < cfg.k := hcfg.hpos hm_zero
    by_cases h01 : ((Nat.beq (Nat.mod mask 2) 1) == (Nat.beq (Nat.mod (Nat.div mask 2) 2) 1)) = true
    · rw [if_pos h01] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      have hne_S : S.Nonempty := by
        by_contra hemp
        have hc0 : cnt = 0 := by rw [hcnt_eq]; simp [Finset.not_nonempty_iff_eq_empty.mp hemp]
        have hbr := maskBlockRange0_spec_aux cfg.pos cfg.k mask 0 99 0
        have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have h0f : Nat.beq (Nat.mod mask 2) 1 = false := by
          have h0not : 0 ∉ S := by rw [hS0]; simp
          have hne1 : mask % 2 ≠ 1 := fun h =>
            h0not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by unfold bitAt; simpa using h⟩)
          have : mask % 2 = 0 := by omega
          change Nat.beq (mask % 2) 1 = false; rw [this]; rfl
        rw [h0f] at hok
        have hmn_ex : (maskBlockRange0 cfg.pos cfg.k mask 0 99 0).1 = 99 := by
          rcases hbr.2.2.2.1 with h | ⟨x, hx, _⟩
          · exact h
          · exfalso; have : x ∈ S := by simpa [S, maskSet] using hx
            rw [hS0] at this; simp at this
        have hmx_ex : (maskBlockRange0 cfg.pos cfg.k mask 0 99 0).2 = 0 := by
          rcases hbr.2.2.2.2 with h | ⟨x, hx, _⟩
          · exact h
          · exfalso; have : x ∈ S := by simpa [S, maskSet] using hx
            rw [hS0] at this; simp at this
        have hcnt0 : (maskStats cfg.k mask 0 0 0 0).1 = 0 := hc0
        simp only [Bool.false_eq_true, ↓reduceIte, hcnt0, hmn_ex, hmx_ex, Nat.add_eq, Nat.sub_eq] at hok
        have := Nat.eq_of_beq_eq_true hok.1; omega
      obtain ⟨hbd, hmn_ex, hmx_ex⟩ := maskBlockRange0_spec cfg.pos cfg.k mask hk99 (by omega) hne_S
      set mn := (maskBlockRange0 cfg.pos cfg.k mask 0 99 0).1
      set mx := (maskBlockRange0 cfg.pos cfg.k mask 0 99 0).2
      have h0_iff : Nat.beq (Nat.mod mask 2) 1 = decide (0 ∈ S) := by
        by_cases h0s : 0 ∈ S
        · have h1 : mask % 2 = 1 := by
            have := (Finset.mem_filter.mp h0s).2; simpa [bitAt] using this
          rw [decide_eq_true h0s]; change Nat.beq (mask % 2) 1 = true; rw [h1]; rfl
        · have hne1 : mask % 2 ≠ 1 := fun h => h0s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [bitAt] using h⟩)
          have h0 : mask % 2 = 0 := by omega
          rw [decide_eq_false h0s]; change Nat.beq (mask % 2) 1 = false; rw [h0]; rfl
      have h1_iff : Nat.beq (Nat.mod (Nat.div mask 2) 2) 1 = decide (1 ∈ S) := by
        by_cases h1s : 1 ∈ S
        · have h1 : (mask / 2) % 2 = 1 := by
            have := (Finset.mem_filter.mp h1s).2; simpa [bitAt] using this
          rw [decide_eq_true h1s]; change Nat.beq ((mask / 2) % 2) 1 = true; rw [h1]; rfl
        · have hne1 : (mask / 2) % 2 ≠ 1 := fun h => h1s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [bitAt] using h⟩)
          have h0 : (mask / 2) % 2 = 0 := by omega
          rw [decide_eq_false h1s]; change Nat.beq ((mask / 2) % 2) 1 = false; rw [h0]; rfl
      rw [h0_iff, h1_iff] at h01
      rw [h0_iff] at hok
      have h01' : decide (0 ∈ S) = decide (1 ∈ S) := by simpa using h01
      have hspan : mx - mn + 1 = if decide (0 ∈ S) then S.card - 1 else S.card := by
        have := Nat.eq_of_beq_eq_true hok.1
        rw [hst.1] at this
        simpa [Nat.add_eq, Nat.sub_eq] using this
      have hnotfull : ¬(mn = 0 ∧ mx = lLen cfg - 1) := by
        rintro ⟨hmn0, hmx0⟩
        have hllen : lLen cfg = cfg.k - 1 := by simp [lLen, hm_zero, Nat.sub_eq]
        rw [hllen] at hmx0
        have hmx2 : mx = cfg.k - 2 := by omega
        have hb1 : Nat.beq mn 0 = true := by rw [hmn0]; rfl
        have hb2 : Nat.beq mx (Nat.sub cfg.k 2) = true := by rw [hmx2, Nat.sub_eq]; exact nat_beq_self _
        have : (Nat.beq mn 0 && Nat.beq mx (Nat.sub cfg.k 2)) = true := by rw [hb1, hb2]; rfl
        exact Bool.false_ne_true (hok.2.symm.trans this)
      have hbi_eq : ∀ z, blockIdx0 cfg.pos z =
          if z ≤ 1 then cfg.pos else if z ≤ cfg.pos + 1 then z - 2 else z - 1 := by
        intro z; unfold blockIdx0
        by_cases h1 : z ≤ 1
        · rw [if_pos (Nat.ble_eq_true_of_le h1), if_pos h1]
        · have h1f : Nat.ble z 1 = false := by
            cases h : Nat.ble z 1 with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true h) h1
          rw [if_neg (by simp [h1f]), if_neg h1]
          by_cases h2 : z ≤ cfg.pos + 1
          · rw [if_pos (by simp only [Nat.add_eq]; exact Nat.ble_eq_true_of_le h2), if_pos h2, Nat.sub_eq]
          · have h2f : Nat.ble z (Nat.add cfg.pos 1) = false := by
              cases h : Nat.ble z (Nat.add cfg.pos 1) with
              | false => rfl
              | true => have := Nat.le_of_ble_eq_true h; simp only [Nat.add_eq] at this; exact absurd this h2
            rw [if_neg (by simp [h2f]), if_neg h2, Nat.sub_eq]
      have hmn_mx : mn ≤ mx := by rcases hmn_ex with ⟨z, hz, hze⟩; rw [← hze]; exact (hbd z hz).2
      have hmx_lt : mx < lLen cfg := by
        rcases hmx_ex with ⟨z, hz, hze⟩
        have hzlt : z < cfg.k := Finset.mem_range.mp (hsub_range hz)
        have : blockIdx0 cfg.pos z < cfg.k - 1 := by rw [hbi_eq z]; split_ifs <;> omega
        simp only [lLen, hm_zero, nat_beq_self, ↓reduceIte, Nat.sub_eq]; omega
      have hinj_bi : ∀ x y, x < cfg.k → y < cfg.k → blockIdx0 cfg.pos x = blockIdx0 cfg.pos y →
          x = y ∨ (x ≤ 1 ∧ y ≤ 1) := by
        intro x y _ _ heq; rw [hbi_eq x, hbi_eq y] at heq
        split_ifs at heq <;> first | (left; omega) | (right; omega)
      let T : Finset Nat := (Finset.range cfg.k).filter fun i => mn ≤ blockIdx0 cfg.pos i ∧ blockIdx0 cfg.pos i ≤ mx
      have hsub_T : S ⊆ T := fun z hz => Finset.mem_filter.mpr ⟨hsub_range hz, hbd z hz⟩
      have hT_card : T.card = (Finset.Icc mn mx).card + if cfg.pos ∈ Finset.Icc mn mx then 1 else 0 := by
        have hpart : T = (Finset.Icc mn mx).biUnion fun b => T.filter fun i => blockIdx0 cfg.pos i = b := by
          ext i; rw [Finset.mem_biUnion]
          constructor
          · intro hi; have hi' := Finset.mem_filter.mp hi
            exact ⟨blockIdx0 cfg.pos i, Finset.mem_Icc.mpr hi'.2, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
          · rintro ⟨_, _, hi⟩; exact (Finset.mem_filter.mp hi).1
        rw [hpart, Finset.card_biUnion]
        · have hfib : ∀ b ∈ Finset.Icc mn mx,
              (T.filter fun i => blockIdx0 cfg.pos i = b).card = if b = cfg.pos then 2 else 1 := by
            intro b hb
            have hblt : b < cfg.k - 1 := by
              have := (Finset.mem_Icc.mp hb).2
              simp only [lLen, hm_zero, nat_beq_self, ↓reduceIte, Nat.sub_eq] at hmx_lt; omega
            by_cases hbp : b = cfg.pos
            · subst hbp
              have heqF : T.filter (fun i => blockIdx0 cfg.pos i = cfg.pos) = {0, 1} := by
                ext i; simp only [Finset.mem_filter, T, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨hi, _⟩, hbi⟩
                  rcases hinj_bi i 0 hi (by omega) (by rw [hbi]; rfl) with rfl | ⟨hi1, _⟩
                  · left; rfl
                  · omega
                · rintro (rfl | rfl)
                  · exact ⟨⟨by omega, Finset.mem_Icc.mp hb⟩, rfl⟩
                  · exact ⟨⟨by omega, Finset.mem_Icc.mp hb⟩, rfl⟩
              rw [heqF]; simp
            · simp only [hbp, ↓reduceIte]
              let w := if b < cfg.pos then b + 2 else b + 1
              have hw_lt : w < cfg.k := by dsimp [w]; split_ifs <;> omega
              have hw_bi : blockIdx0 cfg.pos w = b := by rw [hbi_eq w]; dsimp [w]; split_ifs <;> omega
              have heqF : T.filter (fun i => blockIdx0 cfg.pos i = b) = {w} := by
                ext i; simp only [Finset.mem_filter, T, Finset.mem_range, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨hi, _⟩, hbi⟩
                  rcases hinj_bi i w hi hw_lt (hbi.trans hw_bi.symm) with rfl | ⟨_, hw1⟩
                  · rfl
                  · exfalso; dsimp [w] at hw1; split_ifs at hw1 <;> omega
                · rintro rfl; exact ⟨⟨hw_lt, by rw [hw_bi]; exact Finset.mem_Icc.mp hb⟩, hw_bi⟩
              rw [heqF, Finset.card_singleton]
          rw [Finset.sum_congr rfl hfib]
          have : ∑ b ∈ Finset.Icc mn mx, (if b = cfg.pos then 2 else 1) =
              (∑ _b ∈ Finset.Icc mn mx, 1) + ∑ b ∈ Finset.Icc mn mx, (if b = cfg.pos then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> omega
          rw [this, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_eq']
        · intro b1 _ b2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      have hIcc_card : (Finset.Icc mn mx).card = mx - mn + 1 := by rw [Nat.card_Icc]; omega
      have hpos_iff : cfg.pos ∈ Finset.Icc mn mx → 0 ∈ S := by
        intro hpin; by_contra h0not
        have h0f : decide (0 ∈ S) = false := decide_eq_false h0not
        rw [h0f] at hspan h01'
        have h1not : 1 ∉ S := fun h1 => by rw [decide_eq_true h1] at h01'; exact Bool.false_ne_true h01'
        have him_sub' : S.image (blockIdx0 cfg.pos) ⊆ (Finset.Icc mn mx).erase cfg.pos := by
          intro b hb; rcases Finset.mem_image.mp hb with ⟨z, hz, rfl⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr (hbd z hz)⟩
          intro hbp
          rcases hinj_bi z 0 (Finset.mem_range.mp (hsub_range hz)) (by omega) (by rw [hbp]; rfl) with rfl | ⟨hz1, _⟩
          · exact h0not hz
          · have : z = 0 ∨ z = 1 := by omega
            rcases this with rfl | rfl <;> [exact h0not hz; exact h1not hz]
        have hinj_on : Set.InjOn (blockIdx0 cfg.pos) (S : Set Nat) := by
          intro x hx y hy heq
          rcases hinj_bi x y (Finset.mem_range.mp (hsub_range hx)) (Finset.mem_range.mp (hsub_range hy)) heq with rfl | ⟨hx1, _⟩
          · rfl
          · exfalso; have : x = 0 ∨ x = 1 := by omega
            rcases this with rfl | rfl <;> [exact h0not hx; exact h1not hx]
        have hle := Finset.card_le_card him_sub'
        rw [Finset.card_image_of_injOn hinj_on, Finset.card_erase_of_mem hpin, hIcc_card] at hle
        simp only [Bool.false_eq_true, ↓reduceIte] at hspan; omega
      have hT_le : T.card ≤ S.card := by
        rw [hT_card, hIcc_card]
        by_cases hpin : cfg.pos ∈ Finset.Icc mn mx
        · have h0in := hpos_iff hpin
          have h0t : decide (0 ∈ S) = true := decide_eq_true h0in
          rw [h0t] at hspan; simp only [hpin, ↓reduceIte] at hspan ⊢
          have : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0in⟩; omega
        · simp only [hpin, ↓reduceIte, add_zero]
          by_cases h0in : 0 ∈ S
          · exfalso; have := hbd 0 h0in; have hbi0 : blockIdx0 cfg.pos 0 = cfg.pos := rfl
            rw [hbi0] at this; exact hpin (Finset.mem_Icc.mpr this)
          · have h0f : decide (0 ∈ S) = false := decide_eq_false h0in
            rw [h0f] at hspan; simp only [Bool.false_eq_true, ↓reduceIte] at hspan; omega
      have hTeq : S = T := Finset.eq_of_subset_of_card_le hsub_T hT_le
      have hseg_eq : evalVec a cfg.k (segCoord cfg mn mx) = ∑ i ∈ S, a i := by
        rw [← evalVec_bitAt]
        refine evalVec_congr a cfg.k fun i hi => ?_
        have hbc : ∀ b, blockCoord cfg b i = if b = blockIdx0 cfg.pos i then 1 else 0 := by
          intro b; unfold blockCoord; rw [hbi_eq i]; simp only [hm_zero, ↓reduceIte]
          by_cases hi1 : i ≤ 1
          · rw [if_pos hi1]
            by_cases hb1 : b < cfg.pos
            · rw [if_pos hb1, if_neg (by omega), if_neg (ne_of_lt hb1)]
            · by_cases hb2 : b = cfg.pos
              · subst hb2; rw [if_neg hb1, if_pos rfl, if_pos (by omega), if_pos rfl]
              · rw [if_neg hb1, if_neg hb2, if_neg (by omega), if_neg hb2]
          · rw [if_neg hi1]
            by_cases hi2 : i ≤ cfg.pos + 1
            · rw [if_pos hi2]
              by_cases hb1 : b < cfg.pos
              · rw [if_pos hb1]
                by_cases he : b = i - 2
                · rw [if_pos (by omega), if_pos he]
                · rw [if_neg (by omega), if_neg he]
              · by_cases hb2 : b = cfg.pos
                · rw [if_neg hb1, if_pos hb2, if_neg (by omega), if_neg (by omega)]
                · rw [if_neg hb1, if_neg hb2, if_neg (by omega), if_neg (by omega)]
            · rw [if_neg hi2]
              by_cases hb1 : b < cfg.pos
              · rw [if_pos hb1, if_neg (by omega), if_neg (by omega)]
              · by_cases hb2 : b = cfg.pos
                · rw [if_neg hb1, if_pos hb2, if_neg (by omega), if_neg (by omega)]
                · rw [if_neg hb1, if_neg hb2]
                  by_cases he : b = i - 1
                  · rw [if_pos (by omega), if_pos he]
                  · rw [if_neg (by omega), if_neg he]
        unfold segCoord; simp_rw [hbc]
        have hiff : blockIdx0 cfg.pos i ∈ Finset.Icc mn mx ↔ bitAt mask i = 1 := by
          have : i ∈ T ↔ i ∈ S := by rw [hTeq]
          simpa [T, S, maskSet, Finset.mem_filter, Finset.mem_range, hi, Finset.mem_Icc] using this
        by_cases hm_in : blockIdx0 cfg.pos i ∈ Finset.Icc mn mx
        · rw [Finset.sum_eq_single (blockIdx0 cfg.pos i)]
          · simp [hiff.mp hm_in]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd hm_in h
        · rw [Finset.sum_eq_zero]
          · have hne1 : bitAt mask i ≠ 1 := fun h => hm_in (hiff.mpr h)
            have hle1 := bitAt_le_one mask i; omega
          · intro b hb; have : b ≠ blockIdx0 cfg.pos i := fun he => hm_in (he ▸ hb); simp [this]
      rw [← hseg_eq]
      exact hcfg.hseg mn mx hmn_mx hmx_lt hnotfull
    · rw [if_neg h01] at hok; simp at hok
  · rw [if_neg hcm0] at hok
    have hm_ne : cfg.m ≠ 0 := fun h => hcm0 (by rw [h]; rfl)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hlo_2m : 2 * cfg.m ≤ lo := by simpa [Nat.mul_eq] using Nat.le_of_ble_eq_true hok.1.1
    have hspan : hi - lo + 1 = S.card := by
      rw [← hcnt_eq]; simpa [Nat.add_eq, Nat.sub_eq] using Nat.eq_of_beq_eq_true hok.1.2
    have hne_S : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hlo_mem, hhi_mem, hbd⟩ := hst.2 hne_S
    have hle_lh : lo ≤ hi := (hbd hi hhi_mem).1
    have hhi_lt : hi < cfg.k := Finset.mem_range.mp (hsub_range hhi_mem)
    have hsub_Icc : S ⊆ Finset.Icc lo hi := fun x hx => Finset.mem_Icc.mpr (hbd x hx)
    have hSeq : S = Finset.Icc lo hi :=
      Finset.eq_of_subset_of_card_le hsub_Icc (by rw [Nat.card_Icc]; omega)
    let u := lo - 2 * cfg.m
    let v := hi - 2 * cfg.m
    have hllen : lLen cfg = cfg.k - 2 * cfg.m := by
      have hb : Nat.beq cfg.m 0 = false := by cases h : cfg.m with | zero => exact absurd h hm_ne | succ _ => rfl
      simp only [lLen, hb, Bool.false_eq_true, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
    by_cases hfullL : u = 0 ∧ v = lLen cfg - 1
    · -- Full L' with zs = false! Since all matched pairs sum to 0, ∑ L' = ∑ A ≠ 0!
      have hzsF : cfg.zs = false := by
        cases hz : cfg.zs with
        | false => rfl
        | true =>
          exfalso
          have hc_eq : cnt = cfg.k - 2 * cfg.m := by rw [hcnt_eq]; omega
          have hb : Nat.beq cnt (Nat.sub cfg.k (Nat.mul 2 cfg.m)) = true := by
            simp only [Nat.sub_eq, Nat.mul_eq, hc_eq]; exact nat_beq_self _
          have : (cfg.zs && Nat.beq cnt (Nat.sub cfg.k (Nat.mul 2 cfg.m))) = true := by rw [hz, hb]; rfl
          exact Bool.false_ne_true (hok.2.symm.trans this)
      have hlo_eq : lo = 2 * cfg.m := by omega
      have hhi_eq : hi = cfg.k - 1 := by omega
      have hsum_pairs : ∀ n ≤ cfg.m, ∑ i ∈ Finset.range (2 * n), a i = 0 := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih (by omega), zero_add]
          exact (hcfg.hmatched n (by omega)).2
      have hsplit_tot : ∑ i ∈ Finset.range cfg.k, a i =
          (∑ i ∈ Finset.range (2 * cfg.m), a i) + ∑ i ∈ S, a i := by
        rw [hSeq, hlo_eq, hhi_eq]
        have hun : Finset.range cfg.k = Finset.range (2 * cfg.m) ∪ Finset.Icc (2 * cfg.m) (cfg.k - 1) := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        rw [hun, Finset.sum_union]
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      rw [hsum_pairs cfg.m le_rfl, zero_add] at hsplit_tot
      rw [← hsplit_tot]
      have hs := hcfg.hsum; simp only [hzsF, Bool.false_eq_true, ↓reduceIte] at hs
      exact hs
    · -- Proper contiguous segment of L'!
      have hev_eq : evalVec a cfg.k (segCoord cfg u v) = ∑ i ∈ S, a i := by
        rw [← evalVec_bitAt]
        refine evalVec_congr a cfg.k fun i hi' => ?_
        unfold segCoord
        have hbc : ∀ b, blockCoord cfg b i = if i = 2 * cfg.m + b then 1 else 0 := by
          intro b; unfold blockCoord; simp [hm_ne]
        simp_rw [hbc]
        by_cases him : i ∈ S
        · have hi_icc : i ∈ Finset.Icc lo hi := by rwa [← hSeq]
          have hi1 := (Finset.mem_Icc.mp hi_icc).1
          have hi2 := (Finset.mem_Icc.mp hi_icc).2
          have hbit1 : bitAt mask i = 1 := (Finset.mem_filter.mp him).2
          rw [Finset.sum_eq_single (i - 2 * cfg.m)]
          · rw [if_pos (by omega), hbit1]
          · intro b _ hb; rw [if_neg (by omega)]
          · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
        · have hi_not : i ∉ Finset.Icc lo hi := by rwa [← hSeq]
          have hbit0 : bitAt mask i = 0 := by
            have hne1 : bitAt mask i ≠ 1 := fun h => him (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', h⟩)
            have := bitAt_le_one mask i; omega
          rw [Finset.sum_eq_zero]
          · exact hbit0.symm
          · intro b hb
            have := Finset.mem_Icc.mp hb
            have : i ≠ 2 * cfg.m + b := fun h => hi_not (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rw [if_neg this]
      rw [← hev_eq]
      exact hcfg.hseg u v (by omega) (by omega) hfullL
lemma isForbPairMask_sound {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) {pm nm : Nat}
    (hpm_lt : pm < 2 ^ cfg.k) (hnm_lt : nm < 2 ^ cfg.k)
    (hdisj : ∀ i < cfg.k, bitAt pm i = 0 ∨ bitAt nm i = 0)
    (hok : isForbPairMask cfg pm nm = true) :
    evalVec a cfg.k (bitAt pm) ≠ evalVec a cfg.k (bitAt nm) := by
  unfold isForbPairMask at hok; dsimp only at hok
  split_ifs at hok with hnm0 hpm0 h11 hm0
  · have h0 : nm = 0 := Nat.eq_of_beq_eq_true hnm0
    rw [h0, evalVec_congr a cfg.k fun i _ => bitAt_zero i, evalVec_zero]
    exact isForbMask_sound hcfg hk0 hk99 hok
  · have h0 : pm = 0 := Nat.eq_of_beq_eq_true hpm0
    rw [h0, evalVec_congr a cfg.k fun i _ => bitAt_zero i, evalVec_zero]
    exact (isForbMask_sound hcfg hk0 hk99 hok).symm
  · simp only [Bool.and_eq_true] at h11
    have hp1 : (maskSet cfg.k pm).card = 1 := by
      rw [← (maskStats_spec cfg.k pm).1]; exact Nat.eq_of_beq_eq_true h11.1
    have hn1 : (maskSet cfg.k nm).card = 1 := by
      rw [← (maskStats_spec cfg.k nm).1]; exact Nat.eq_of_beq_eq_true h11.2
    rcases Finset.card_eq_one.mp hp1 with ⟨i, hi⟩
    rcases Finset.card_eq_one.mp hn1 with ⟨j, hj⟩
    have hi_mem : i ∈ maskSet cfg.k pm := by rw [hi]; simp
    have hj_mem : j ∈ maskSet cfg.k nm := by rw [hj]; simp
    have hi_lt : i < cfg.k := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
    have hj_lt : j < cfg.k := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hij : i ≠ j := by
      intro heq; subst heq
      have hbi : bitAt pm i = 1 := (Finset.mem_filter.mp hi_mem).2
      have hbj : bitAt nm i = 1 := (Finset.mem_filter.mp hj_mem).2
      rcases hdisj i hi_lt with h | h <;> omega
    rw [evalVec_bitAt, evalVec_bitAt, hi, hj, Finset.sum_singleton, Finset.sum_singleton]
    exact hcfg.hinj i hi_lt j hj_lt hij
  · have hm_zero : cfg.m = 0 := Nat.eq_of_beq_eq_true hm0
    have hk2 : 2 ≤ cfg.k := by have := hcfg.hpos hm_zero; omega
    have hmask3 : maskSet cfg.k 3 = {0, 1} := by
      ext x; simp only [maskSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hb⟩
        by_contra hne; push Not at hne
        have : 4 ≤ 2 ^ x := by
          have hx2 : 2 ≤ x := by omega
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) hx2
        unfold bitAt at hb; rw [Nat.div_eq_of_lt (by omega)] at hb; simp at hb
      · rintro (rfl | rfl)
        · exact ⟨by omega, by unfold bitAt; decide⟩
        · exact ⟨by omega, by unfold bitAt; decide⟩
    have hge4 : ∀ x : Nat, x < 2 ^ cfg.k → (maskSet cfg.k x).card = 1 → 4 ≤ x →
        ∃ j, 2 ≤ j ∧ j < cfg.k ∧ maskSet cfg.k x = {j} := by
      intro x hx_lt hxc h4
      rcases Finset.card_eq_one.mp hxc with ⟨j, hj⟩
      have hj_mem : j ∈ maskSet cfg.k x := by rw [hj]; simp
      have hj_lt : j < cfg.k := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      refine ⟨j, ?_, hj_lt, hj⟩
      by_contra hlt2
      have hbin : ∀ n y, y < 2 ^ n → y = ∑ i ∈ Finset.range n, bitAt y i * 2 ^ i := by
        intro n
        induction n with
        | zero => intro y hy; simp at hy; simp [hy]
        | succ k' ih =>
          intro y hy
          rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
          have hq : y / 2 < 2 ^ k' := by rw [pow_succ'] at hy; omega
          have hih := ih (y / 2) hq
          have hsum_eq : ∑ i ∈ Finset.range k', bitAt y (i + 1) * 2 ^ (i + 1) =
              2 * ∑ i ∈ Finset.range k', bitAt (y / 2) i * 2 ^ i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [bitAt_succ, pow_succ']; ring
          rw [hsum_eq, ← hih]; unfold bitAt; simp; omega
      have hx_eq : x = ∑ i ∈ Finset.range cfg.k, bitAt x i * 2 ^ i := hbin cfg.k x hx_lt
      have hx_pow : x = 2 ^ j := by
        rw [hx_eq, Finset.sum_eq_single j]
        · rw [(Finset.mem_filter.mp hj_mem).2, one_mul]
        · intro i hi hne
          have hni : i ∉ maskSet cfg.k x := by rw [hj]; simpa using hne
          have hne1 : bitAt x i ≠ 1 := fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩)
          have hle1 := bitAt_le_one x i
          rw [show bitAt x i = 0 by omega, zero_mul]
        · intro h; exact absurd (Finset.mem_range.mpr hj_lt) h
      have : 2 ^ j ≤ 2 := by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> norm_num
      omega
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hp3, hn1⟩, h4⟩ | ⟨⟨hn3, hp1⟩, h4⟩
    · have hp3' : pm = 3 := Nat.eq_of_beq_eq_true hp3
      have hn1' : (maskSet cfg.k nm).card = 1 := by
        rw [← (maskStats_spec cfg.k nm).1]; exact Nat.eq_of_beq_eq_true hn1
      obtain ⟨j, hj2, hjlt, hjeq⟩ := hge4 nm hnm_lt hn1' (Nat.le_of_ble_eq_true h4)
      rw [evalVec_bitAt, evalVec_bitAt, hp3', hmask3, hjeq, Finset.sum_pair (by omega), Finset.sum_singleton]
      exact hcfg.hmerge hm_zero j hj2 hjlt
    · have hn3' : nm = 3 := Nat.eq_of_beq_eq_true hn3
      have hp1' : (maskSet cfg.k pm).card = 1 := by
        rw [← (maskStats_spec cfg.k pm).1]; exact Nat.eq_of_beq_eq_true hp1
      obtain ⟨j, hj2, hjlt, hjeq⟩ := hge4 pm hpm_lt hp1' (Nat.le_of_ble_eq_true h4)
      rw [evalVec_bitAt, evalVec_bitAt, hn3', hmask3, hjeq, Finset.sum_pair (by omega), Finset.sum_singleton]
      exact (hcfg.hmerge hm_zero j hj2 hjlt).symm
lemma checkFormula_sound {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) {eqs : List Nat}
    (heqs : ∀ e ∈ eqs, IsZero01 a cfg.k e) {f : Nat}
    (hok : checkFormula cfg eqs f = true) : False := by
  unfold checkFormula at hok
  dsimp only at hok
  have heval : ∃ wP wN : Nat → Nat,
      let r := if Nat.beq (Nat.mod f 2) 0 then
        evalUnit (Nat.div (Nat.div f 2) 1024) (Nat.mod (Nat.div f 2) 1024) 0 0 0 0 eqs
      else evalGen eqs (Nat.div f 2) 12 0 0 0 0
      (∀ i < cfg.k, wP i ≤ r.2.2.1) ∧ (∀ i < cfg.k, wN i ≤ r.2.2.2) ∧
      r.1 = ∑ i ∈ Finset.range cfg.k, wP i * 65536 ^ i ∧
      r.2.1 = ∑ i ∈ Finset.range cfg.k, wN i * 65536 ^ i ∧
      evalVec a cfg.k wP = 0 ∧ evalVec a cfg.k wN = 0 := by
    split_ifs
    · exact evalUnit_sound a cfg.k eqs heqs _ _ 0 0 0 0 (fun _ => 0) (fun _ => 0)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by simp) (by simp) (evalVec_zero a cfg.k) (evalVec_zero a cfg.k)
    · exact evalGen_sound a cfg.k heqs 12 _ 0 0 0 0 (fun _ => 0) (fun _ => 0)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by simp) (by simp) (evalVec_zero a cfg.k) (evalVec_zero a cfg.k)
  rcases heval with ⟨wP, wN, hwP, hwN, hpA, hnA, hzP, hzN⟩
  set r := if Nat.beq (Nat.mod f 2) 0 then
    evalUnit (Nat.div (Nat.div f 2) 1024) (Nat.mod (Nat.div f 2) 1024) 0 0 0 0 eqs
  else evalGen eqs (Nat.div f 2) 12 0 0 0 0
  split_ifs at hok with hw
  · simp only [Bool.and_eq_true] at hw
    have hpW : r.2.2.1 ≤ 65534 := Nat.le_of_ble_eq_true hw.1
    have hnW : r.2.2.2 ≤ 65534 := Nat.le_of_ble_eq_true hw.2
    cases hex : extractDiff cfg.k r.1 r.2.1 0 0 1 with
    | none => rw [hex] at hok; simp at hok
    | some p =>
      rw [hex] at hok
      obtain ⟨hpm, hnm, hdisj, hev⟩ := extractDiff_sound a cfg.k
        (fun i hi => by have := hwP i hi; omega) (fun i hi => by have := hwN i hi; omega)
        hpA hnA hzP hzN hex
      exact isForbPairMask_sound hcfg hk0 hk99 hpm hnm hdisj hok hev
lemma cancelPairs_eval {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) :
    ∀ n ≤ cfg.m, ∀ mask : Nat,
      evalVec a cfg.k (bitAt (cancelPairs n mask)) = evalVec a cfg.k (bitAt mask) := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ p ih =>
    intro hp mask
    unfold cancelPairs; dsimp only
    rw [ih (by omega)]
    split_ifs with hboth
    · simp only [Bool.and_eq_true] at hboth
      obtain ⟨hlt, hpair⟩ := hcfg.hmatched p (by omega)
      have h0 : bitAt mask (2 * p) = 1 := by
        have := Nat.eq_of_beq_eq_true hboth.1
        rwa [pow2_eq, Nat.mul_eq] at this
      have h1 : bitAt mask (2 * p + 1) = 1 := by
        have := Nat.eq_of_beq_eq_true hboth.2
        rw [Nat.mul_eq, pow2_eq, Nat.mul_eq, ← pow_succ] at this
        exact this
      set b0 := 2 ^ (2 * p)
      set b1 := 2 ^ (2 * p + 1)
      have hb0_pos : 0 < b0 := Nat.two_pow_pos (2 * p)
      have hb1_eq : b1 = 2 * b0 := by dsimp only [b0, b1]; rw [pow_succ']
      have hsub_eq : Nat.sub (Nat.sub mask (pow2 (Nat.mul 2 p))) (Nat.mul (pow2 (Nat.mul 2 p)) 2) =
          mask - b0 - b1 := by
        simp only [Nat.sub_eq, Nat.mul_eq, pow2_eq, b0, b1, pow_succ]
      rw [hsub_eq]
      have hdiv0 : mask / b0 % 2 = 1 := h0
      have hdiv1 : (mask / b0) / 2 % 2 = 1 := by
        have h1' : mask / (b0 * 2) % 2 = 1 := by
          unfold bitAt at h1; rw [pow_succ] at h1; exact h1
        rwa [Nat.div_div_eq_div_mul]
      have hge3 : 3 ≤ mask / b0 := by
        set q := mask / b0
        have hq0 : q % 2 = 1 := hdiv0
        have hq1 : q / 2 % 2 = 1 := hdiv1
        have hq2 : 1 ≤ q / 2 := by
          by_contra h; push Not at h
          rw [Nat.lt_one_iff.mp h] at hq1; simp at hq1
        have hq_div := Nat.div_add_mod q 2
        omega
      have hge : 3 * b0 ≤ mask := by
        have := Nat.mul_div_le mask b0; nlinarith
      have hsum_m : (mask - b0 - b1) + 3 * b0 = mask := by omega
      have hdiv_step : mask / b0 = (mask - b0 - b1) / b0 + 3 := by
        conv_lhs => rw [← hsum_m, show 3 * b0 = b0 * 3 by ring, Nat.add_mul_div_left _ _ hb0_pos]
      have hdiv4_eq : ((mask - b0 - b1) / b0) / 4 = (mask / b0) / 4 := by
        set q := (mask - b0 - b1) / b0
        have hq0 : (q + 3) % 2 = 1 := by rw [← hdiv_step]; exact hdiv0
        have hq1 : (q + 3) / 2 % 2 = 1 := by rw [← hdiv_step]; exact hdiv1
        rw [hdiv_step]
        have hqr : q = 4 * (q / 4) + q % 4 := (Nat.div_add_mod q 4).symm
        set k := q / 4
        set r := q % 4
        have hr_lt : r < 4 := Nat.mod_lt q (by omega)
        rw [hqr] at hq0 hq1 ⊢
        interval_cases r
        · omega
        · omega
        · have : (4 * k + 2 + 3) / 2 = 2 * k + 2 := by omega
          rw [this] at hq1; omega
        · omega
      have hbit_sub : ∀ i < cfg.k,
          bitAt (mask - b0 - b1) i + (if i = 2 * p ∨ i = 2 * p + 1 then 1 else 0) = bitAt mask i := by
        intro i hi
        have h3b0 : ∀ t, bitAt (mask - b0 - b1) t =
            if t = 2 * p ∨ t = 2 * p + 1 then 0 else bitAt mask t := by
          intro t
          by_cases ht1 : t < 2 * p
          · have hdvd : 2 ^ (t + 1) ∣ b0 := Nat.pow_dvd_pow 2 ht1
            rcases hdvd with ⟨q, hq⟩
            have hq2 : 3 * b0 = 2 ^ t * (2 * (3 * q)) := by rw [hq, pow_succ]; ring
            have hneq : ¬(t = 2 * p ∨ t = 2 * p + 1) := by omega
            rw [if_neg hneq]
            unfold bitAt
            conv_rhs => rw [← hsum_m, hq2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
            omega
          · by_cases ht2 : t = 2 * p
            · subst ht2; rw [if_pos (Or.inl rfl)]
              unfold bitAt; change (mask - b0 - b1) / b0 % 2 = 0; omega
            · by_cases ht3 : t = 2 * p + 1
              · subst ht3; rw [if_pos (Or.inr rfl)]
                unfold bitAt
                have h2 : (mask - b0 - b1) / 2 ^ (2 * p + 1) = ((mask - b0 - b1) / b0) / 2 := by
                  rw [Nat.div_div_eq_div_mul, ← pow_succ]
                rw [h2]; omega
              · have htgt : 2 * p + 2 ≤ t := by omega
                have hneq : ¬(t = 2 * p ∨ t = 2 * p + 1) := by omega
                rw [if_neg hneq]
                have hdiv4 : ((mask - b0 - b1) / b0) / 4 = (mask / b0) / 4 := hdiv4_eq
                have hpow_t : 2 ^ t = b0 * 4 * 2 ^ (t - (2 * p + 2)) := by
                  dsimp only [b0]
                  rw [show 2 ^ (2 * p) * 4 = 2 ^ (2 * p + 2) by rw [pow_succ, pow_succ]; ring,
                    ← pow_add, show 2 * p + 2 + (t - (2 * p + 2)) = t by omega]
                unfold bitAt
                rw [hpow_t, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                  ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv4]
        rw [h3b0 i]
        by_cases h : i = 2 * p ∨ i = 2 * p + 1
        · rcases h with rfl | rfl
          · simp [h0]
          · simp [h1]
        · simp [h]
      have hev : evalVec a cfg.k (fun i => bitAt (mask - b0 - b1) i + (if i = 2 * p ∨ i = 2 * p + 1 then 1 else 0)) =
          evalVec a cfg.k (bitAt mask) := evalVec_congr a cfg.k hbit_sub
      rw [evalVec_add] at hev
      have hpair_ev : evalVec a cfg.k (fun i => if i = 2 * p ∨ i = 2 * p + 1 then 1 else 0) = 0 := by
        have hsp : evalVec a cfg.k (fun i => if i = 2 * p ∨ i = 2 * p + 1 then 1 else 0) =
            evalVec a cfg.k (fun i => if i = 2 * p then 1 else 0) +
            evalVec a cfg.k (fun i => if i = 2 * p + 1 then 1 else 0) := by
          rw [← evalVec_add]
          refine evalVec_congr a cfg.k fun i _ => ?_
          by_cases h1' : i = 2 * p <;> by_cases h2' : i = 2 * p + 1 <;> simp [h1', h2']
        rw [hsp, evalVec_ind a cfg.k (2 * p) (by omega), evalVec_ind a cfg.k (2 * p + 1) hlt, hpair]
      rw [hpair_ev, add_zero] at hev
      exact hev
    · rfl
lemma popAt_spec : ∀ (xs : List Nat) (n : Nat), n < xs.length →
    let (v, rest) := popAt xs n
    List.Perm (v :: rest) xs := by
  intro xs
  induction xs with
  | nil => intro n hn; simp at hn
  | cons x xs ih =>
    intro n hn
    cases n with
    | zero => exact List.Perm.refl _
    | succ n' =>
      simp only [popAt]
      have hih := ih n' (by simp at hn; omega)
      exact (List.Perm.swap x _ _).trans (List.Perm.cons x hih)
lemma lehmerDigits_spec : ∀ (k r code : Nat) (acc : List Nat),
    (∀ i < acc.length, acc[i]! < r - 1 - i) → acc.length + 1 = r →
    let ds := lehmerDigits k r code acc
    ds.length = k + acc.length ∧
    ∀ i < ds.length, ds[i]! < k + r - 1 - i := by
  intro k
  induction k with
  | zero =>
    intro r code acc hacc hlen
    exact ⟨by simp [lehmerDigits], fun i hi => by simpa [lehmerDigits] using hacc i hi⟩
  | succ k' ih =>
    intro r code acc hacc hlen
    unfold lehmerDigits
    have hacc' : ∀ i < (Nat.mod code r :: acc).length, (Nat.mod code r :: acc)[i]! < (Nat.add r 1) - 1 - i := by
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem!_cons_zero, Nat.add_eq, Nat.sub_zero, Nat.add_sub_cancel]
        exact Nat.mod_lt code (by omega)
      | succ i' =>
        simp only [List.getElem!_cons_succ, Nat.add_eq]
        have hi' : i' < acc.length := by simp at hi; omega
        have := hacc i' hi'
        omega
    have hih := ih (Nat.add r 1) (Nat.div code r) (Nat.mod code r :: acc) hacc' (by simp [Nat.add_eq]; omega)
    refine ⟨by simp at hih ⊢; omega, fun i hi => ?_⟩
    have h2 := hih.2 i hi
    simp only [Nat.add_eq] at h2 ⊢
    omega
lemma applyDigits_perm : ∀ (ds avail : List Nat),
    ds.length = avail.length →
    (∀ i < ds.length, ds[i]! < ds.length - i) →
    List.Perm (applyDigits avail ds) avail := by
  intro ds
  induction ds with
  | nil =>
    intro avail hlen _
    cases avail with
    | nil => exact List.Perm.refl _
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    intro avail hlen hbd
    have hd_lt : d < avail.length := by
      have h0 := hbd 0 (by simp)
      simp only [List.getElem!_cons_zero, List.length_cons, Nat.sub_zero] at h0
      rw [← hlen]; exact h0
    unfold applyDigits
    have hpop := popAt_spec avail d hd_lt
    have hrest_len : (popAt avail d).2.length = ds.length := by
      have hpl := hpop.length_eq
      simp only [List.length_cons] at hpl hlen
      omega
    have hih := ih (popAt avail d).2 hrest_len.symm (fun i hi => by
      have h1 := hbd (i + 1) (by simp; omega)
      simp only [List.getElem!_cons_succ, List.length_cons] at h1
      omega)
    exact (List.Perm.cons _ hih).trans hpop
lemma rangeList_spec : ∀ (n i : Nat),
    (rangeList n i).length = n ∧ (rangeList n i).Nodup ∧
    ∀ x, x ∈ rangeList n i ↔ i ≤ x ∧ x < i + n := by
  intro n
  induction n with
  | zero => intro i; exact ⟨rfl, List.nodup_nil, fun x => by simp [rangeList]⟩
  | succ n' ih =>
    intro i
    obtain ⟨hl, hnd, hmem⟩ := ih (Nat.add i 1)
    simp only [Nat.add_eq] at hmem
    refine ⟨by simp [rangeList, hl], ?_, ?_⟩
    · simp only [rangeList, List.nodup_cons]
      exact ⟨fun h => by have := (hmem i).mp h; omega, hnd⟩
    · intro x; simp only [rangeList, List.mem_cons, hmem]; omega
lemma decodeLehmer_perm (k code : Nat) :
    (decodeLehmer k code).length = k ∧ (decodeLehmer k code).Nodup ∧
    (∀ x ∈ decodeLehmer k code, x < k) := by
  have hds := lehmerDigits_spec k 1 code [] (fun i hi => by simp at hi) rfl
  have hr := rangeList_spec k 0
  have hds_len : (lehmerDigits k 1 code []).length = k := by simpa using hds.1
  have hperm : List.Perm (decodeLehmer k code) (rangeList k 0) :=
    applyDigits_perm _ _ (by rw [hds_len, hr.1]) (fun i hi => by
      have h2 := hds.2 i hi
      rw [hds_len]; omega)
  refine ⟨hperm.length_eq.trans hr.1, hperm.nodup_iff.mpr hr.2.1, fun x hx => ?_⟩
  have := (hr.2.2 x).mp (hperm.subset hx)
  omega
def subVec (s : List Nat) : Nat := (s.map bpow).sum
def subMask (s : List Nat) : Nat := (s.map pow2).sum
lemma subVec_append (s t : List Nat) : subVec (s ++ t) = subVec s + subVec t := by
  simp [subVec, List.map_append, List.sum_append]
lemma subMask_append (s t : List Nat) : subMask (s ++ t) = subMask s + subMask t := by
  simp [subMask, List.map_append, List.sum_append]
lemma subVec_rep {k : Nat} {s : List Nat} (hnd : s.Nodup) (hlt : ∀ x ∈ s, x < k) :
    subVec s = ∑ i ∈ Finset.range k, (if i ∈ s then 1 else 0) * 65536 ^ i := by
  induction s with
  | nil => simp [subVec]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x < k := hlt x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y < k := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    have hstep : subVec (x :: xs) = 65536 ^ x + subVec xs := by
      simp only [subVec, List.map_cons, List.sum_cons, bpow_eq]
    rw [hstep, ih hnd.2 hxs]
    have hsp : ∑ i ∈ Finset.range k, (if i ∈ x :: xs then 1 else 0) * 65536 ^ i =
        (∑ i ∈ Finset.range k, (if i = x then 1 else 0) * 65536 ^ i) +
        (∑ i ∈ Finset.range k, (if i ∈ xs then 1 else 0) * 65536 ^ i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hix : i = x
      · subst hix; simp [hnd.1]
      · by_cases hmem : i ∈ xs <;> simp [hix, hmem]
    rw [hsp, sum_ind_bpow k x hx]
lemma evalVec_mem_list {G : Type} [AddCommGroup G] (a : Nat → G) {k : Nat}
    {s : List Nat} (hnd : s.Nodup) (hlt : ∀ x ∈ s, x < k) :
    evalVec a k (fun i => if i ∈ s then 1 else 0) = (s.map a).sum := by
  induction s with
  | nil => simp [evalVec]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x < k := hlt x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y < k := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    rw [← ih hnd.2 hxs]
    have hsp : evalVec a k (fun i => if i ∈ x :: xs then 1 else 0) =
        evalVec a k (fun i => if i = x then 1 else 0) +
        evalVec a k (fun i => if i ∈ xs then 1 else 0) := by
      rw [← evalVec_add]
      refine evalVec_congr a k fun i _ => ?_
      by_cases hix : i = x
      · subst hix; simp [hnd.1]
      · by_cases hmem : i ∈ xs <;> simp [hix, hmem]
    rw [hsp, evalVec_ind a k x hx]
lemma isZero01_subVec {G : Type} [AddCommGroup G] {a : Nat → G} {k : Nat}
    {s : List Nat} (hnd : s.Nodup) (hlt : ∀ x ∈ s, x < k) (hsum : (s.map a).sum = 0) :
    IsZero01 a k (subVec s) :=
  ⟨fun i => if i ∈ s then 1 else 0, fun _ _ => by dsimp only; split_ifs <;> omega,
   subVec_rep hnd hlt, by rw [evalVec_mem_list a hnd hlt, hsum]⟩
lemma bitAt_subMask {k : Nat} {s : List Nat} (hnd : s.Nodup) (hlt : ∀ x ∈ s, x < k) :
    ∀ i < k, bitAt (subMask s) i = if i ∈ s then 1 else 0 := by
  have hrep : subMask s = ∑ j ∈ Finset.range k, (if j ∈ s then 1 else 0) * 2 ^ j := by
    induction s with
    | nil => simp [subMask]
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have hx : x < k := hlt x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, y < k := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
      have hstep : subMask (x :: xs) = 2 ^ x + subMask xs := by
        simp only [subMask, List.map_cons, List.sum_cons, pow2_eq]
      rw [hstep, ih hnd.2 hxs]
      have hsp : ∑ j ∈ Finset.range k, (if j ∈ x :: xs then 1 else 0) * 2 ^ j =
          (∑ j ∈ Finset.range k, (if j = x then 1 else 0) * 2 ^ j) +
          (∑ j ∈ Finset.range k, (if j ∈ xs then 1 else 0) * 2 ^ j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjx : j = x
        · subst hjx; simp [hnd.1]
        · by_cases hmem : j ∈ xs <;> simp [hjx, hmem]
      rw [hsp]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr hx) h
  have hbit_sum : ∀ (n : Nat) (f : Nat → Nat), (∀ j < n, f j ≤ 1) →
      ∀ i < n, bitAt (∑ j ∈ Finset.range n, f j * 2 ^ j) i = f i := by
    intro n
    induction n with
    | zero => intro _ _ i hi; omega
    | succ n' ih =>
      intro f hf i hi
      have hsp : ∑ j ∈ Finset.range (n' + 1), f j * 2 ^ j =
          f 0 + 2 * ∑ j ∈ Finset.range n', f (j + 1) * 2 ^ j := by
        rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
      have hf0 : f 0 ≤ 1 := hf 0 (Nat.zero_lt_succ n')
      cases i with
      | zero => unfold bitAt; rw [hsp]; simp; omega
      | succ i' =>
        rw [← bitAt_succ, hsp]
        have hdiv : (f 0 + 2 * ∑ j ∈ Finset.range n', f (j + 1) * 2 ^ j) / 2 =
            ∑ j ∈ Finset.range n', f (j + 1) * 2 ^ j := by omega
        rw [hdiv]
        exact ih (fun j => f (j + 1)) (fun j hj => hf (j + 1) (by omega)) i' (by omega)
  rw [hrep]
  exact hbit_sum k (fun j => if j ∈ s then 1 else 0) (fun _ _ => by split_ifs <;> omega)
lemma collectEnd_mem {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) (isStart : Bool) :
    ∀ (ys pre : List Nat) (vec mask : Nat),
      pre ≠ [] → (pre ++ ys).Nodup → (∀ z ∈ pre ++ ys, z < cfg.k) →
      vec = subVec pre → mask = subMask pre →
      ∀ r, 1 ≤ r → r ≤ ys.length → ¬(isStart = true ∧ r = ys.length) →
      (((pre ++ ys.take r).map a).sum = 0) →
      subVec (pre ++ ys.take r) ∈ collectEnd cfg isStart ys vec mask := by
  intro ys
  induction ys with
  | nil => intro _ _ _ _ _ _ _ _ r _ hr2; simp at hr2; omega
  | cons y ys ih =>
    intro pre vec mask hne hnd hlt hvec hmask r hr1 hr2 hnotfull hsum
    have hnd_step : (pre ++ [y]).Nodup :=
      hnd.sublist (List.Sublist.append_left (List.Sublist.cons_cons y (List.nil_sublist ys)) pre)
    have hlt_step : ∀ z ∈ pre ++ [y], z < cfg.k := fun z hz => by
      apply hlt; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl)
    have hvec' : Nat.add vec (bpow y) = subVec (pre ++ [y]) := by
      rw [Nat.add_eq, hvec, subVec_append]; simp [subVec]
    have hmask' : Nat.add mask (pow2 y) = subMask (pre ++ [y]) := by
      rw [Nat.add_eq, hmask, subMask_append]; simp [subMask]
    have hnot_skip_1 : r = 1 → isForbAny cfg (Nat.add mask (pow2 y)) = false := by
      intro hr; subst hr
      simp only [List.take_succ_cons, List.take_zero] at hsum
      cases hsk : isForbAny cfg (Nat.add mask (pow2 y)) with
      | false => rfl
      | true =>
        exfalso
        have hev : evalVec a cfg.k (bitAt (subMask (pre ++ [y]))) = ((pre ++ [y]).map a).sum := by
          rw [← evalVec_mem_list a hnd_step hlt_step]
          exact evalVec_congr a cfg.k (bitAt_subMask hnd_step hlt_step)
        unfold isForbAny at hsk
        simp only [Bool.or_eq_true] at hsk
        rcases hsk with h1 | h2
        · have hne0 := isForbMask_sound hcfg hk0 hk99 h1
          rw [hmask'] at hne0
          exact hne0 (hev.trans hsum)
        · split_ifs at h2 with hm0
          have hne0 := isForbMask_sound hcfg hk0 hk99 h2
          rw [cancelPairs_eval hcfg cfg.m le_rfl, hmask'] at hne0
          exact hne0 (hev.trans hsum)
    cases ys with
    | nil =>
      have hr : r = 1 := by simp at hr2; omega
      have hisF : isStart = false := by
        cases isStart with | false => rfl | true => exfalso; exact hnotfull ⟨rfl, by simp [hr]⟩
      unfold collectEnd
      simp only [hisF, Bool.false_eq_true, ↓reduceIte, hnot_skip_1 hr, List.mem_singleton]
      simp only [hr, List.take_succ_cons, List.take_zero]
      exact hvec'.symm
    | cons y2 ys2 =>
      unfold collectEnd
      by_cases hr : r = 1
      · simp only [hnot_skip_1 hr, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        left; simp only [hr, List.take_succ_cons, List.take_zero]; exact hvec'.symm
      · have hih := ih (pre ++ [y]) (Nat.add vec (bpow y)) (Nat.add mask (pow2 y))
          (by simp) (by simpa [List.append_assoc] using hnd)
          (by intro z hz; apply hlt; simpa [List.append_assoc] using hz)
          hvec' hmask' (r - 1) (by omega) (by simp at hr2 ⊢; omega)
          (by rintro ⟨h1, h2⟩; exact hnotfull ⟨h1, by simp at h2 ⊢; omega⟩)
          (by
            have htk : pre ++ (y :: y2 :: ys2).take r = (pre ++ [y]) ++ (y2 :: ys2).take (r - 1) := by
              cases r with | zero => omega | succ r' => simp [List.append_assoc]
            rwa [← htk])
        have htk : pre ++ (y :: y2 :: ys2).take r = (pre ++ [y]) ++ (y2 :: ys2).take (r - 1) := by
          cases r with | zero => omega | succ r' => simp [List.append_assoc]
        rw [htk]
        dsimp only
        split_ifs
        · exact hih
        · exact List.mem_cons_of_mem _ hih
lemma collectIntervals_mem {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) :
    ∀ (l : List Nat) (isStart : Bool) (i j : Nat),
      l.Nodup → (∀ z ∈ l, z < cfg.k) →
      i + 2 ≤ j → j ≤ l.length → ¬(isStart = true ∧ i = 0 ∧ j = l.length) →
      ((((l.take j).drop i).map a).sum = 0) →
      subVec ((l.take j).drop i) ∈ collectIntervals cfg isStart l := by
  intro l
  induction l with
  | nil => intro _ i j _ _ hij hj; simp at hj; omega
  | cons x rest ih =>
    intro isStart i j hnd hlt hij hj hnotfull hsum
    cases rest with
    | nil => simp at hj; omega
    | cons y ys =>
      unfold collectIntervals
      cases i with
      | zero =>
        rw [List.mem_append]; left
        have htake : ((x :: y :: ys).take j).drop 0 = [x] ++ (y :: ys).take (j - 1) := by
          cases j with | zero => omega | succ j' => simp
        rw [htake] at hsum ⊢
        exact collectEnd_mem hcfg hk0 hk99 isStart (y :: ys) [x] (bpow x) (pow2 x)
          (by simp) hnd hlt (by simp [subVec]) (by simp [subMask])
          (j - 1) (by omega) (by simp at hj ⊢; omega)
          (by rintro ⟨h1, h2⟩; exact hnotfull ⟨h1, rfl, by simp at h2 ⊢; omega⟩) hsum
      | succ i' =>
        rw [List.mem_append]; right
        have hdrop : ((x :: y :: ys).take j).drop (i' + 1) = ((y :: ys).take (j - 1)).drop i' := by
          cases j with | zero => omega | succ j' => simp
        rw [hdrop] at hsum ⊢
        exact ih false i' (j - 1) (List.nodup_cons.mp hnd).2
          (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
          (by omega) (by simp at hj ⊢; omega) (by simp) hsum
def StackRefuted {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat) (stack : List (List Nat)) : Prop :=
  ∀ eqs ∈ stack, ¬(∀ e ∈ eqs, IsZero01 a k e)
lemma runAction_sound {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) :
    ∀ (act : Action) (stack stack' : List (List Nat)) (br br' : BReader),
      runAction cfg stack br act = some (stack', br') →
      StackRefuted a cfg.k stack' →
      StackRefuted a cfg.k stack := by
  intro act
  induction act with
  | leaf f =>
    intro stack stack' br br' hrun href
    cases stack with
    | nil => simp [runAction] at hrun
    | cons eqs rest =>
      unfold runAction at hrun; dsimp only at hrun
      split_ifs at hrun with hchk
      · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, _⟩ := hrun
        intro ctx hctx hzero
        rcases List.mem_cons.mp hctx with rfl | hr
        · exact checkFormula_sound hcfg hk0 hk99 hzero hchk
        · exact href ctx hr hzero
  | seq a1 a2 ih1 ih2 =>
    intro stack stack' br br' hrun href
    unfold runAction at hrun
    cases h1 : runAction cfg stack br a1 with
    | none => rw [h1] at hrun; simp at hrun
    | some p =>
      rw [h1] at hrun
      exact ih1 stack p.1 br p.2 h1 (ih2 p.1 stack' p.2 br' hrun href)
  | escUnit =>
    intro stack stack' br br' hrun href
    cases stack with
    | nil => simp [runAction] at hrun
    | cons eqs rest =>
      unfold runAction at hrun; dsimp only at hrun
      split_ifs at hrun with hchk
      · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, _⟩ := hrun
        intro ctx hctx hzero
        rcases List.mem_cons.mp hctx with rfl | hr
        · exact checkFormula_sound hcfg hk0 hk99 hzero hchk
        · exact href ctx hr hzero
  | escGen =>
    intro stack stack' br br' hrun href
    cases stack with
    | nil => simp [runAction] at hrun
    | cons eqs rest =>
      unfold runAction at hrun; dsimp only at hrun
      split_ifs at hrun with hchk
      · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, _⟩ := hrun
        intro ctx hctx hzero
        rcases List.mem_cons.mp hctx with rfl | hr
        · exact checkFormula_sound hcfg hk0 hk99 hzero hchk
        · exact href ctx hr hzero
  | branch =>
    intro stack stack' br br' hrun href
    cases stack with
    | nil => simp [runAction] at hrun
    | cons eqs rest =>
      unfold runAction at hrun; dsimp only at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      set perm := decodeLehmer cfg.k (br.readBits 19).1
      intro ctx hctx hzero
      rcases List.mem_cons.mp hctx with rfl | hr
      · obtain ⟨hlen, hnd, hlt⟩ := decodeLehmer_perm cfg.k (br.readBits 19).1
        change perm.length = cfg.k at hlen
        change perm.Nodup at hnd
        change ∀ x ∈ perm, x < cfg.k at hlt
        obtain ⟨i, j, hij, hj, hnotfull, hsum⟩ := hcfg.hnotseq perm hlen hnd hlt
        have hsum' : (((perm.take j).drop i).map a).sum = 0 := by rwa [List.map_drop, List.map_take]
        have hsub_nd : ((perm.take j).drop i).Nodup :=
          (hnd.sublist (List.take_sublist j perm)).sublist (List.drop_sublist i _)
        have hsub_lt : ∀ z ∈ (perm.take j).drop i, z < cfg.k := fun z hz =>
          hlt z ((List.take_sublist j perm).subset ((List.drop_sublist i _).subset hz))
        have hij2 : i + 2 ≤ j := by
          by_contra hlt2
          have hj1 : j = i + 1 := by omega
          have hlen1 : ((perm.take j).drop i).length = 1 := by
            simp only [List.length_drop, List.length_take, Nat.min_eq_left (hj.trans (le_of_eq hlen.symm))]; omega
          rcases List.length_eq_one_iff.mp hlen1 with ⟨z, hz⟩
          rw [hz] at hsum'
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum'
          exact hcfg.hzero z (hsub_lt z (by rw [hz]; simp)) hsum'
        have hmem_v : subVec ((perm.take j).drop i) ∈ collectIntervals cfg true perm :=
          collectIntervals_mem hcfg hk0 hk99 perm true i j hnd hlt hij2 (by omega)
            (by rintro ⟨_, rfl, hjl⟩; exact hnotfull ⟨rfl, by omega⟩) hsum'
        have hctx_mem : (subVec ((perm.take j).drop i) :: ctx) ∈
            (collectIntervals cfg true perm).map (fun v => v :: ctx) ++ rest :=
          List.mem_append_left _ (List.mem_map_of_mem hmem_v)
        refine href _ hctx_mem ?_
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact isZero01_subVec hsub_nd hsub_lt hsum'
        · exact hzero e he'
      · exact href ctx (List.mem_append_right _ hr) hzero
lemma runInner_sound {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) (ht : HTree) :
    ∀ (fuel : Nat) (stack stack' : List (List Nat)) (br br' : BReader),
      runInner cfg ht fuel stack br = some (stack', br') →
      StackRefuted a cfg.k stack' →
      StackRefuted a cfg.k stack := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack stack' br br' hrun href
    simp only [runInner, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun; exact href
  | succ fuel' ih =>
    intro stack stack' br br' hrun href
    cases stack with
    | nil => intro _ h; simp at h
    | cons eqs rest =>
      unfold runInner at hrun; dsimp only at hrun
      cases ha : runAction cfg (eqs :: rest) (decodeHuff br ht).2 (decodeHuff br ht).1 with
      | none => rw [ha] at hrun; simp at hrun
      | some p =>
        rw [ha] at hrun
        exact runAction_sound hcfg hk0 hk99 _ _ p.1 _ p.2 ha (ih p.1 stack' p.2 br' hrun href)
lemma runOuter_sound_aux {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) (ht : HTree) :
    ∀ (outer : Nat) (stack : List (List Nat)) (br : BReader),
      runOuter cfg ht outer stack br = true → StackRefuted a cfg.k stack := by
  intro outer
  induction outer with
  | zero =>
    intro stack br hok
    unfold runOuter at hok
    cases stack with
    | nil => intro _ h; simp at h
    | cons _ _ => simp at hok
  | succ o' ih =>
    intro stack br hok
    cases stack with
    | nil => intro _ h; simp at h
    | cons eqs rest =>
      unfold runOuter at hok; dsimp only at hok
      cases hi : runInner cfg ht 128 (eqs :: rest) br with
      | none => rw [hi] at hok; simp at hok
      | some p =>
        rw [hi] at hok
        exact runInner_sound hcfg hk0 hk99 ht 128 _ p.1 _ p.2 hi (ih p.1 p.2 hok)
theorem runOuter_sound {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) (ht : HTree) (outer : Nat) (chs : List (List Nat))
    (hok : runOuter cfg ht outer [initEqs cfg] (BReader.ofChunks chs) = true) : False :=
  runOuter_sound_aux hcfg hk0 hk99 ht outer [initEqs cfg] (BReader.ofChunks chs) hok
    (initEqs cfg) (List.mem_singleton_self _) (initEqs_valid hcfg)
lemma stackRefuted_nil {G : Type} [AddCommGroup G] (a : Nat → G) (k : Nat) :
    StackRefuted a k [] := fun _ h => nomatch h
lemma stackRefuted_append {G : Type} [AddCommGroup G] {a : Nat → G} {k : Nat}
    {s1 s2 : List (List Nat)} (h1 : StackRefuted a k s1) (h2 : StackRefuted a k s2) :
    StackRefuted a k (s1 ++ s2) := by
  intro ctx hctx
  rcases List.mem_append.mp hctx with h | h
  · exact h1 ctx h
  · exact h2 ctx h
lemma stackRefuted_split {G : Type} [AddCommGroup G] {a : Nat → G} {k : Nat}
    (n : Nat) (s : List (List Nat))
    (h1 : StackRefuted a k (s.take n)) (h2 : StackRefuted a k (s.drop n)) :
    StackRefuted a k s := by
  rw [← List.take_append_drop n s]
  exact stackRefuted_append h1 h2
lemma branch_step_sound {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99)
    (code : Nat) (eqs : List Nat)
    (hsub : StackRefuted a cfg.k ((collectIntervals cfg true (decodeLehmer cfg.k code)).map (fun v => v :: eqs))) :
    StackRefuted a cfg.k [eqs] := by
  intro ctx hctx hzero
  simp only [List.mem_singleton] at hctx; subst hctx
  set perm := decodeLehmer cfg.k code
  obtain ⟨hlen, hnd, hlt⟩ := decodeLehmer_perm cfg.k code
  change perm.length = cfg.k at hlen; change perm.Nodup at hnd; change ∀ x ∈ perm, x < cfg.k at hlt
  obtain ⟨i, j, hij, hj, hnotfull, hsum⟩ := hcfg.hnotseq perm hlen hnd hlt
  have hsum' : (((perm.take j).drop i).map a).sum = 0 := by rwa [List.map_drop, List.map_take]
  have hsub_nd : ((perm.take j).drop i).Nodup :=
    (hnd.sublist (List.take_sublist j perm)).sublist (List.drop_sublist i _)
  have hsub_lt : ∀ z ∈ (perm.take j).drop i, z < cfg.k := fun z hz =>
    hlt z ((List.take_sublist j perm).subset ((List.drop_sublist i _).subset hz))
  have hij2 : i + 2 ≤ j := by
    by_contra hlt2
    have hj1 : j = i + 1 := by omega
    have hlen1 : ((perm.take j).drop i).length = 1 := by
      simp only [List.length_drop, List.length_take, Nat.min_eq_left (hj.trans (le_of_eq hlen.symm))]; omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨z, hz⟩
    rw [hz] at hsum'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum'
    exact hcfg.hzero z (hsub_lt z (by rw [hz]; simp)) hsum'
  have hmem_v : subVec ((perm.take j).drop i) ∈ collectIntervals cfg true perm :=
    collectIntervals_mem hcfg hk0 hk99 perm true i j hnd hlt hij2 (by omega)
      (by rintro ⟨_, rfl, hjl⟩; exact hnotfull ⟨rfl, by omega⟩) hsum'
  refine hsub _ (List.mem_map_of_mem hmem_v) ?_
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · exact isZero01_subVec hsub_nd hsub_lt hsum'
  · exact hzero e he'
lemma stackRefuted_branch_singleton {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99)
    (code : Nat) (s : List (List Nat)) (hlen : s.length = 1)
    (hsub : StackRefuted a cfg.k ((collectIntervals cfg true (decodeLehmer cfg.k code)).map (fun v => v :: s.headD []))) :
    StackRefuted a cfg.k s := by
  cases s with
  | nil => simp at hlen
  | cons eqs rest =>
    have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst hnil
    exact branch_step_sound hcfg hk0 hk99 code eqs hsub
lemma runOuter_sound_ex {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (hk0 : 0 < cfg.k) (hk99 : cfg.k ≤ 99) (ht : HTree)
    {st : List (List Nat)} (h : ∃ o chs, runOuter cfg ht o st (BReader.ofChunks chs) = true) :
    StackRefuted a cfg.k st := by
  rcases h with ⟨o, chs, hok⟩
  exact runOuter_sound_aux hcfg hk0 hk99 ht o st (BReader.ofChunks chs) hok
lemma false_of_stackRefuted_init {G : Type} [AddCommGroup G] {cfg : CertCfg} {a : Nat → G}
    (hcfg : ValidCfg cfg a) (h : StackRefuted a cfg.k [initEqs cfg]) : False :=
  h (initEqs cfg) (List.mem_singleton_self _) (initEqs_valid hcfg)
lemma extract_inv_pairs_aux {G : Type} [AddCommGroup G] [DecidableEq G] :
    ∀ (n : Nat) (A : Finset G), A.card = n → (0 : G) ∉ A →
      ∃ (m : Nat) (P : List G),
        P.length = 2 * m ∧ P.Nodup ∧ P.toFinset ⊆ A ∧
        (∀ p < m, P.getD (2 * p) 0 + P.getD (2 * p + 1) 0 = 0) ∧
        (∀ x ∈ A \ P.toFinset, ∀ y ∈ A \ P.toFinset, x ≠ y → x + y ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hcard h0
    by_cases hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ 0
    · refine ⟨0, [], rfl, List.nodup_nil, by simp, fun p hp => by omega, ?_⟩
      simpa using hno
    · push Not at hno
      rcases hno with ⟨x, hx, y, hy, hxy, hxy0⟩
      let A' : Finset G := (A.erase x).erase y
      have h0' : (0 : G) ∉ A' := fun h => h0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hy' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      have hcard' : A'.card = n - 2 := by
        dsimp only [A']
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hcard]
        omega
      have h2le : 2 ≤ n := by
        have h1 : 1 ≤ (A.erase x).card := Finset.card_pos.mpr ⟨y, hy'⟩
        rw [Finset.card_erase_of_mem hx, hcard] at h1; omega
      obtain ⟨m, P, hlen, hnd, hsub, hpair, hrem⟩ := ih (n - 2) (by omega) A' hcard' h0'
      have hx_not : x ∉ P := fun h =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hsub (List.mem_toFinset.mpr h)))).1 rfl
      have hy_not : y ∉ P := fun h =>
        (Finset.mem_erase.mp (hsub (List.mem_toFinset.mpr h))).1 rfl
      refine ⟨m + 1, x :: y :: P, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]; omega
      · simp [List.nodup_cons, hxy, hx_not, hy_not, hnd]
      · intro z hz
        simp only [List.toFinset_cons, Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hzP
        · exact hx
        · exact hy
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hsub hzP))
      · intro p hp
        cases p with
        | zero => simpa using hxy0
        | succ p' =>
          have h1 : (x :: y :: P).getD (2 * (p' + 1)) 0 = P.getD (2 * p') 0 := by
            have : 2 * (p' + 1) = 2 * p' + 2 := by omega
            rw [this]; rfl
          have h2 : (x :: y :: P).getD (2 * (p' + 1) + 1) 0 = P.getD (2 * p' + 1) 0 := by
            have : 2 * (p' + 1) + 1 = (2 * p' + 1) + 2 := by omega
            rw [this]; rfl
          rw [h1, h2]
          exact hpair p' (by omega)
      · have hsdiff : A \ (x :: y :: P).toFinset = A' \ P.toFinset := by
          ext z
          simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, A',
            Finset.mem_erase, not_or]
          tauto
        rw [hsdiff]
        exact hrem
/-- Given a duplicate-free list `l` of length `k` with `l.toFinset = A` and `¬Sequenceable A`,
    every permutation `perm` of `0..k-1` has a proper zero sub-interval in `perm.map (fun i => l.getD i 0)`. -/
lemma notseq_of_list {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (hns : ¬Sequenceable A) {l : List G} {k : Nat}
    (hlen : l.length = k) (hnd : l.Nodup) (hfin : l.toFinset = A) :
    ∀ perm : List Nat, perm.length = k → perm.Nodup → (∀ x ∈ perm, x < k) →
      ∃ i j, i < j ∧ j ≤ k ∧ ¬(i = 0 ∧ j = k) ∧
        (((perm.map (fun i => l.getD i 0)).take j).drop i).sum = 0 := by
  intro perm hplen hpnd hplt
  let a : Nat → G := fun i => l.getD i 0
  have ha_inj : ∀ i < k, ∀ j < k, a i = a j → i = j := by
    intro i hi j hj heq
    have hi' : i < l.length := by omega
    have hj' : j < l.length := by omega
    have heq' : l[i] = l[j] := by
      simpa [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        List.getElem?_eq_getElem hj'] using heq
    have hfin : (⟨i, hi'⟩ : Fin l.length) = ⟨j, hj'⟩ :=
      List.nodup_iff_injective_getElem.mp hnd heq'
    exact congrArg Fin.val hfin
  have hp_mem : ∀ i < k, i ∈ perm := by
    intro i hi
    have hsub : perm.toFinset ⊆ Finset.range k := fun x hx =>
      Finset.mem_range.mpr (hplt x (List.mem_toFinset.mp hx))
    have hcard : perm.toFinset.card = (Finset.range k).card := by
      rw [List.toFinset_card_of_nodup hpnd, hplen, Finset.card_range]
    have heq : perm.toFinset = Finset.range k :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hi)
  have hmap_nd : (perm.map a).Nodup := by
    rw [List.nodup_map_iff_inj_on hpnd]
    intro x hx y hy heq
    exact ha_inj x (hplt x hx) y (hplt y hy) heq
  have hmap_fin : (perm.map a).toFinset = A := by
    rw [← hfin]
    ext g
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < l.length := by have := hplt i hi; omega
      simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem hi'
    · intro hg
      rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
      refine ⟨i, hp_mem i (by omega), ?_⟩
      simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  by_contra hno
  push Not at hno
  apply hns
  refine ⟨perm.map a, hmap_nd, hmap_fin, ?_⟩
  rw [sequenceable_iff_drop_sum]
  intro i j hij hj hne
  simp only [List.length_map, hplen] at hj hne
  exact hno i j hij hj (fun h0 hjk => hne ⟨h0, hjk⟩)
lemma list_drop_take_sum_eq_evalVec {G : Type} [AddCommGroup G] (l : List G)
    {u v : Nat} (huv : u ≤ v) (hv : v < l.length) :
    ((l.take (v + 1)).drop u).sum = ∑ b ∈ Finset.Icc u v, l.getD b 0 := by
  have hlen : ((l.take (v + 1)).drop u).length = v + 1 - u := by
    simp [Nat.min_eq_left (by omega : v + 1 ≤ l.length)]
  have h1 : ((l.take (v + 1)).drop u).sum =
      ∑ t ∈ Finset.range (v + 1 - u), ((l.take (v + 1)).drop u).getD t 0 := by
    have : ∀ (s : List G), s.sum = ∑ t ∈ Finset.range s.length, s.getD t 0 := by
      intro s
      induction s with
      | nil => simp
      | cons hd tl ih =>
        rw [List.sum_cons, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero, ih, add_comm]
    rw [this, hlen]
  rw [h1]
  refine Finset.sum_bij (fun t _ => u + t) ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
  · intro t1 _ t2 _ h; omega
  · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - u, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t ht
    rw [Finset.mem_range] at ht
    have hlt1 : t < ((l.take (v + 1)).drop u).length := by omega
    have hlt2 : u + t < l.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
      List.getElem?_eq_getElem hlt2, Option.getD_some, List.getElem_drop, List.getElem_take]
lemma sum_getD_eq_finset_sum {G : Type} [AddCommGroup G] [DecidableEq G]
    {l : List G} {A : Finset G} {k : Nat}
    (hlen : l.length = k) (hnd : l.Nodup) (hfin : l.toFinset = A) :
    ∑ i ∈ Finset.range k, l.getD i 0 = ∑ x ∈ A, x := by
  have h1 : ∑ i ∈ Finset.range k, l.getD i 0 = l.sum := by
    rw [← hlen]
    clear hlen hnd hfin
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
      simp only [List.getD_cons_succ, List.getD_cons_zero, ih, add_comm]
  rw [h1, ← hfin, List.sum_toFinset _ hnd]
  simp
lemma finset_sum_nsmul {G : Type} [AddCommGroup G] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Nat) (g : G) :
    (∑ x ∈ s, f x) • g = ∑ x ∈ s, (f x) • g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_nsmul, ih, Finset.sum_insert ha]
lemma list_getD_mem {G : Type} [AddCommGroup G] {l : List G} {i : Nat} (hi : i < l.length) :
    l.getD i 0 ∈ l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi
lemma list_getD_inj {G : Type} [AddCommGroup G] {l : List G} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (heq : l.getD i 0 = l.getD j 0) : i = j := by
  have heq' : l[i] = l[j] := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using heq
  have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ := List.nodup_iff_injective_getElem.mp hnd heq'
  exact congrArg Fin.val hfin
lemma exactM_validCfg {G : Type} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∉ A) {k m : Nat}
    (hcard : A.card = k) (hk4 : 4 ≤ k) (hk9 : k ≤ 9) (hm1 : 1 ≤ m)
    {P L' : List G}
    (hPlen : P.length = 2 * m) (hPnd : P.Nodup) (hPsub : P.toFinset ⊆ A)
    (hPpair : ∀ p < m, P.getD (2 * p) 0 + P.getD (2 * p + 1) 0 = 0)
    (hRnoinv : ∀ x ∈ A \ P.toFinset, ∀ y ∈ A \ P.toFinset, x ≠ y → x + y ≠ 0)
    (hLnd : L'.Nodup) (hLfin : L'.toFinset = A \ P.toFinset)
    (hLseq : ∀ i j, i < j → j ≤ L'.length → (L'.take i).sum = (L'.take j).sum → i = 0 ∧ j = L'.length)
    (hns : ¬Sequenceable A) :
    let zs : Bool := decide (∑ x ∈ A, x = 0)
    let cfg : CertCfg := { k := k, m := m, zs := zs, pos := 0 }
    let a : Nat → G := fun i => (P ++ L').getD i 0
    ValidCfg cfg a ∧ 2 * m ≤ k ∧
      ¬(m ≠ 0 ∧ k = 2 * m ∧ zs = false) ∧ ¬(m ≠ 0 ∧ k = 2 * m + 1 ∧ zs = true) := by
  intro zs cfg a
  have h2m_le : 2 * m ≤ k := by
    have := Finset.card_le_card hPsub
    rw [List.toFinset_card_of_nodup hPnd, hPlen, hcard] at this
    exact this
  have hLlen : L'.length = k - 2 * m := by
    have hc : L'.toFinset.card = (A \ P.toFinset).card := congrArg Finset.card hLfin
    rw [List.toFinset_card_of_nodup hLnd, Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub,
      List.toFinset_card_of_nodup hPnd, hPlen, hcard] at hc
    exact hc
  have hdisj : ∀ x ∈ P, ∀ y ∈ L', x ≠ y := by
    intro x hxP y hyL hxy; subst hxy
    have hxR : x ∈ A \ P.toFinset := hLfin ▸ List.mem_toFinset.mpr hyL
    exact (Finset.mem_sdiff.mp hxR).2 (List.mem_toFinset.mpr hxP)
  have hfull_len : (P ++ L').length = k := by simp [hPlen, hLlen]; omega
  have hfull_nd : (P ++ L').Nodup := List.nodup_append.mpr ⟨hPnd, hLnd, hdisj⟩
  have hfull_fin : (P ++ L').toFinset = A := by
    rw [List.toFinset_append, hLfin]
    exact Finset.union_sdiff_of_subset hPsub
  have ha_mem : ∀ i < k, a i ∈ A := fun i hi =>
    hfull_fin ▸ List.mem_toFinset.mpr (list_getD_mem (by omega))
  have ha_inj : ∀ i < k, ∀ j < k, i ≠ j → a i ≠ a j := fun i hi j hj hij heq =>
    hij (list_getD_inj hfull_nd (by omega) (by omega) heq)
  have ha_P : ∀ i < 2 * m, a i = P.getD i 0 := fun i hi => by
    have hi' : i < P.length := by omega
    have hi'' : i < (P ++ L').length := by omega
    simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hi'', Option.getD_some, List.getElem_append_left hi']
  have ha_L : ∀ b < k - 2 * m, a (2 * m + b) = L'.getD b 0 := fun b hb => by
    have h1 : 2 * m + b < (P ++ L').length := by omega
    have h2 : ¬(2 * m + b < P.length) := by omega
    have h3 : b < L'.length := by omega
    simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h3, Option.getD_some, List.getElem_append_right (by omega : P.length ≤ 2 * m + b),
      hPlen, Nat.add_sub_cancel_left]
  have hsumA : ∑ i ∈ Finset.range k, a i = ∑ x ∈ A, x :=
    sum_getD_eq_finset_sum hfull_len hfull_nd hfull_fin
  have hsumP : ∑ i ∈ Finset.range (2 * m), a i = 0 := by
    have hpair_sum : ∀ n ≤ m, ∑ i ∈ Finset.range (2 * n), a i = 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), zero_add]
        rw [ha_P (2 * n) (by omega), ha_P (2 * n + 1) (by omega)]
        exact hPpair n (by omega)
    exact hpair_sum m le_rfl
  refine ⟨?_, h2m_le, ?_, ?_⟩
  · refine ⟨by dsimp only [cfg]; omega,
      fun i hi h => h0 (h ▸ ha_mem i hi),
      fun i hi j hj hij => ha_inj i hi j hj hij,
      ?_, ?_,
      fun hm0 => by dsimp only [cfg] at hm0; omega,
      fun hm0 => by dsimp only [cfg] at hm0; omega,
      ?_, ?_,
      notseq_of_list hns hfull_len hfull_nd hfull_fin⟩
    · intro i hi j hj hij hnm hzero
      dsimp only [cfg] at hi hj hnm
      by_cases hi2m : 2 * m ≤ i
      · have hiR : a i ∈ A \ P.toFinset := by
          have : a i = L'.getD (i - 2 * m) 0 := by
            have := ha_L (i - 2 * m) (by omega); rwa [Nat.add_sub_of_le hi2m] at this
          rw [this, ← hLfin, List.mem_toFinset]
          exact list_getD_mem (by omega)
        have hjR : a j ∈ A \ P.toFinset := by
          have : a j = L'.getD (j - 2 * m) 0 := by
            have := ha_L (j - 2 * m) (by omega); rwa [Nat.add_sub_of_le (by omega : 2 * m ≤ j)] at this
          rw [this, ← hLfin, List.mem_toFinset]
          exact list_getD_mem (by omega)
        exact hRnoinv (a i) hiR (a j) hjR (ha_inj i hi j hj (ne_of_lt hij)) hzero
      · push Not at hi2m
        by_cases hev : i % 2 = 0
        · have hp : i / 2 < m := by omega
          have hmate : a i + a (i + 1) = 0 := by
            rw [ha_P i hi2m, ha_P (i + 1) (by omega)]
            have h1 : 2 * (i / 2) = i := by omega
            have h2 : 2 * (i / 2) + 1 = i + 1 := by omega
            simpa only [h1, h2] using hPpair (i / 2) hp
          have haj : a j = a (i + 1) := add_left_cancel (hzero.trans hmate.symm)
          have hjeq : j = i + 1 := list_getD_inj hfull_nd (by omega) (by omega) haj
          have hmp : isMatchedPair m i j = true := by
            unfold isMatchedPair
            simp only [Bool.and_eq_true, Nat.add_eq, Nat.mul_eq]
            refine ⟨⟨Nat.ble_eq_true_of_le (by omega), ?_⟩, ?_⟩
            · change Nat.beq (i % 2) 0 = true; rw [hev]; rfl
            · rw [hjeq]; exact nat_beq_self _
          exact Bool.false_ne_true (hnm.symm.trans hmp)
        · have hp : i / 2 < m := by omega
          have hmate : a (i - 1) + a i = 0 := by
            rw [ha_P (i - 1) (by omega), ha_P i hi2m]
            have h1 : 2 * (i / 2) = i - 1 := by omega
            have h3 : i - 1 + 1 = i := by omega
            simpa only [h1, h3] using hPpair (i / 2) hp
          have haj : a j = a (i - 1) := add_right_cancel ((add_comm (a i) (a j) ▸ hzero).trans hmate.symm)
          have hjeq : j = i - 1 := list_getD_inj hfull_nd (by omega) (by omega) haj
          omega
    · intro p hp
      dsimp only [cfg] at hp ⊢
      refine ⟨by omega, ?_⟩
      rw [ha_P (2 * p) (by omega), ha_P (2 * p + 1) (by omega)]
      exact hPpair p hp
    · intro u v huv hv hnotfull
      have hm_ne : m ≠ 0 := by omega
      have hllen : lLen cfg = k - 2 * m := by
        have hbeq : Nat.beq m 0 = false := by cases m with | zero => omega | succ _ => rfl
        simp only [lLen, cfg, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
      rw [hllen] at hv hnotfull
      have hev : evalVec a k (segCoord cfg u v) = ((L'.take (v + 1)).drop u).sum := by
        rw [list_drop_take_sum_eq_evalVec L' huv (by omega)]
        unfold evalVec segCoord
        have hbc : ∀ b i, blockCoord cfg b i = if i = 2 * m + b then 1 else 0 := by
          intro b i; unfold blockCoord; simp [cfg, hm_ne]
        simp_rw [hbc, finset_sum_nsmul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hblt : 2 * m + b < k := by have := (Finset.mem_Icc.mp hb).2; omega
        rw [Finset.sum_eq_single (2 * m + b)]
        · rw [if_pos rfl, one_smul, ha_L b (by omega)]
        · intro i _ hne; rw [if_neg hne, zero_smul]
        · intro h; exact absurd (Finset.mem_range.mpr hblt) h
      dsimp only [cfg] at hev ⊢
      rw [hev]
      exact (sequenceable_iff_drop_sum L').mp hLseq u (v + 1) (by omega) (by omega) (by omega)
    · dsimp only [cfg, zs]
      rw [hsumA]
      by_cases hs : ∑ x ∈ A, x = 0 <;> simp [hs]
  · rintro ⟨_, hkeq, hzsF⟩
    have hsum0 : ∑ x ∈ A, x = 0 := by rw [← hsumA, hkeq, hsumP]
    have hzt : zs = true := decide_eq_true hsum0
    exact Bool.false_ne_true (hzsF.symm.trans hzt)
  · rintro ⟨_, hkeq, hzsT⟩
    have hsum0 : ∑ x ∈ A, x = 0 := of_decide_eq_true hzsT
    rw [← hsumA, hkeq, Finset.sum_range_succ, hsumP, zero_add] at hsum0
    exact h0 (hsum0 ▸ ha_mem (2 * m) (by omega))
lemma caseB_validCfg {G : Type} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∉ A) {k : Nat}
    (hcard : A.card = k) (hk4 : 4 ≤ k) (hk9 : k ≤ 9)
    (hnoinv : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ 0)
    {a0 a1 : G} (ha0 : a0 ∈ A) (ha1 : a1 ∈ A) (ha01 : a0 ≠ a1)
    (hnot_mem : a0 + a1 ∉ insert 0 A)
    {L0 : List G} (hL0_nd : L0.Nodup)
    (hL0_fin : L0.toFinset = insert (a0 + a1) ((A.erase a0).erase a1))
    (hL0_seq : ∀ i j, i < j → j ≤ L0.length → (L0.take i).sum = (L0.take j).sum → i = 0 ∧ j = L0.length)
    (hns : ¬Sequenceable A) :
    ∃ (pos : Nat) (a : Nat → G),
      let zs : Bool := decide (∑ x ∈ A, x = 0)
      let cfg : CertCfg := { k := k, m := 0, zs := zs, pos := pos }
      pos ≤ (k - 2) / 2 ∧ ValidCfg cfg a := by
  have ha1_er : a1 ∈ A.erase a0 := Finset.mem_erase.mpr ⟨ha01.symm, ha1⟩
  have hsum_not_er : a0 + a1 ∉ (A.erase a0).erase a1 := fun h =>
    hnot_mem (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  have hL0_len : L0.length = k - 1 := by
    have hc : L0.toFinset.card = (insert (a0 + a1) ((A.erase a0).erase a1)).card :=
      congrArg Finset.card hL0_fin
    rw [List.toFinset_card_of_nodup hL0_nd, Finset.card_insert_of_notMem hsum_not_er,
      Finset.card_erase_of_mem ha1_er, Finset.card_erase_of_mem ha0, hcard] at hc
    omega
  have hmem_L0 : a0 + a1 ∈ L0 := List.mem_toFinset.mp (hL0_fin ▸ Finset.mem_insert_self _ _)
  rcases List.mem_iff_getElem.mp hmem_L0 with ⟨pos0, hpos0_lt, hpos0_eq⟩
  have hexL : ∃ (L' : List G) (pos : Nat),
      L'.Nodup ∧ L'.length = k - 1 ∧
      L'.toFinset = insert (a0 + a1) ((A.erase a0).erase a1) ∧
      (∀ i j, i < j → j ≤ L'.length → (L'.take i).sum = (L'.take j).sum → i = 0 ∧ j = L'.length) ∧
      pos ≤ (k - 2) / 2 ∧ pos < k - 1 ∧ L'.getD pos 0 = a0 + a1 := by
    by_cases hle : pos0 ≤ (k - 2) / 2
    · refine ⟨L0, pos0, hL0_nd, hL0_len, hL0_fin, hL0_seq, hle, by omega, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos0_lt, Option.getD_some]
      exact hpos0_eq
    · refine ⟨L0.reverse, k - 2 - pos0, List.nodup_reverse.mpr hL0_nd, by simp [hL0_len],
        by simpa using hL0_fin, sequenceable_reverse L0 hL0_seq, by omega, by omega, ?_⟩
      have hlt' : k - 2 - pos0 < L0.reverse.length := by simp [hL0_len]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
        List.getElem_reverse]
      have hidx : L0.length - 1 - (k - 2 - pos0) = pos0 := by omega
      simp only [hidx]
      exact hpos0_eq
  rcases hexL with ⟨L', pos, hLnd, hLlen, hLfin, hLseq, hpos_half, hpos_lt, hLpos⟩
  let full : List G := a0 :: a1 :: (L'.take pos ++ L'.drop (pos + 1))
  have hL_split : L' = L'.take pos ++ (a0 + a1) :: L'.drop (pos + 1) := by
    have h1 := List.take_append_drop pos L'
    have hdrop : L'.drop pos = (a0 + a1) :: L'.drop (pos + 1) := by
      have hpos_lt' : pos < L'.length := by omega
      rw [List.drop_eq_getElem_cons hpos_lt']
      congr 1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_lt'] using hLpos
    rw [← hdrop, h1]
  have hrest_nd : (L'.take pos ++ L'.drop (pos + 1)).Nodup := by
    have hsub : List.Sublist (L'.take pos ++ L'.drop (pos + 1)) L' := by
      conv_rhs => rw [hL_split]
      exact List.Sublist.append_left (List.Sublist.cons (a0 + a1) (List.Sublist.refl _)) _
    exact hLnd.sublist hsub
  have hrest_not_sum : a0 + a1 ∉ L'.take pos ++ L'.drop (pos + 1) := by
    have hnd_s : (L'.take pos ++ (a0 + a1) :: L'.drop (pos + 1)).Nodup := hL_split ▸ hLnd
    rw [List.nodup_append] at hnd_s
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnd_s.2.2 (a0 + a1) h1 (a0 + a1) (List.mem_cons_self ..) rfl
    · exact (List.nodup_cons.mp hnd_s.2.1).1 h2
  have hrest_fin : (L'.take pos ++ L'.drop (pos + 1)).toFinset = (A.erase a0).erase a1 := by
    ext x
    simp only [List.mem_toFinset]
    have hmem_L : x ∈ L' ↔ x = a0 + a1 ∨ x ∈ L'.take pos ++ L'.drop (pos + 1) := by
      conv_lhs => rw [hL_split]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hfin_x : x ∈ L' ↔ x = a0 + a1 ∨ x ∈ (A.erase a0).erase a1 := by
      rw [← List.mem_toFinset, hLfin, Finset.mem_insert]
    constructor
    · intro hx
      have hx' := hfin_x.mp (hmem_L.mpr (Or.inr hx))
      rcases hx' with rfl | h
      · exact absurd hx hrest_not_sum
      · exact h
    · intro hx
      have hx' := hmem_L.mp (hfin_x.mpr (Or.inr hx))
      rcases hx' with rfl | h
      · exact absurd hx hsum_not_er
      · exact h
  have ha0_not_rest : a0 ∉ L'.take pos ++ L'.drop (pos + 1) := by
    intro h; have := List.mem_toFinset.mpr h; rw [hrest_fin] at this
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
  have ha1_not_rest : a1 ∉ L'.take pos ++ L'.drop (pos + 1) := by
    intro h; have := List.mem_toFinset.mpr h; rw [hrest_fin] at this
    exact (Finset.mem_erase.mp this).1 rfl
  have hfull_len : full.length = k := by
    dsimp only [full]
    simp only [List.length_cons, List.length_append, List.length_take, List.length_drop, hLlen]
    omega
  have hfull_nd : full.Nodup := by
    dsimp only [full]
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨ha01, ha0_not_rest⟩, ha1_not_rest, hrest_nd⟩
  have hfull_fin : full.toFinset = A := by
    dsimp only [full]
    rw [List.toFinset_cons, List.toFinset_cons, hrest_fin, Finset.insert_erase ha1_er,
      Finset.insert_erase ha0]
  let zs : Bool := decide (∑ x ∈ A, x = 0)
  let cfg : CertCfg := { k := k, m := 0, zs := zs, pos := pos }
  let a : Nat → G := fun i => full.getD i 0
  have ha_mem : ∀ i < k, a i ∈ A := fun i hi =>
    hfull_fin ▸ List.mem_toFinset.mpr (list_getD_mem (by omega))
  have ha_inj : ∀ i < k, ∀ j < k, i ≠ j → a i ≠ a j := fun i hi j hj hij heq =>
    hij (list_getD_inj hfull_nd (by omega) (by omega) heq)
  have ha0_eq : a 0 = a0 := rfl
  have ha1_eq : a 1 = a1 := rfl
  have ha_lt_pos : ∀ b < pos, a (b + 2) = L'.getD b 0 := by
    intro b hb
    have h1 : b < (L'.take pos).length := by simp [hLlen]; omega
    have h2 : b < (L'.take pos ++ L'.drop (pos + 1)).length := by simp [hLlen]; omega
    have h3 : b < L'.length := by omega
    change (L'.take pos ++ L'.drop (pos + 1)).getD b 0 = L'.getD b 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3,
      Option.getD_some, List.getElem_append_left h1, List.getElem_take]
  have ha_gt_pos : ∀ b, pos < b → b < k - 1 → a (b + 1) = L'.getD b 0 := by
    intro b hb1 hb2
    have htake_len : (L'.take pos).length = pos := by simp [hLlen]; omega
    have h2 : b - 1 < (L'.take pos ++ L'.drop (pos + 1)).length := by simp [hLlen]; omega
    have h3 : b < L'.length := by omega
    have hstep : a (b + 1) = (L'.take pos ++ L'.drop (pos + 1)).getD (b - 1) 0 := by
      have : b + 1 = (b - 1) + 2 := by omega
      rw [this]; rfl
    rw [hstep]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3,
      Option.getD_some, List.getElem_append_right (by omega : (L'.take pos).length ≤ b - 1),
      htake_len, List.getElem_drop]
    congr 1; omega
  refine ⟨pos, a, hpos_half, ?_⟩
  refine ⟨by dsimp only; omega,
    fun i hi h => h0 (h ▸ ha_mem i hi),
    fun i hi j hj hij => ha_inj i hi j hj hij,
    ?_, fun p hp => by dsimp only at hp; omega,
    ?_, fun _ => by dsimp only; omega, ?_, ?_,
    notseq_of_list hns hfull_len hfull_nd hfull_fin⟩
  · intro i hi j hj hij _
    exact hnoinv (a i) (ha_mem i hi) (a j) (ha_mem j hj) (ha_inj i hi j hj (ne_of_lt hij))
  · intro _ j _ hj heq
    rw [ha0_eq, ha1_eq] at heq
    exact hnot_mem (Finset.mem_insert_of_mem (heq ▸ ha_mem j hj))
  · intro u v huv hv hnotfull
    have hllen : lLen cfg = k - 1 := rfl
    change v < lLen cfg at hv
    change ¬(u = 0 ∧ v = lLen cfg - 1) at hnotfull
    rw [hllen] at hv hnotfull
    have hev : evalVec a k (segCoord cfg u v) = ((L'.take (v + 1)).drop u).sum := by
      rw [list_drop_take_sum_eq_evalVec L' huv (by omega)]
      unfold evalVec segCoord
      simp_rw [finset_sum_nsmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hblt : b < k - 1 := by have := (Finset.mem_Icc.mp hb).2; omega
      by_cases hb1 : b < pos
      · have hbc : ∀ i, blockCoord cfg b i = if i = b + 2 then 1 else 0 := fun i => by
          unfold blockCoord; simp [cfg, hb1]
        simp_rw [hbc]
        rw [Finset.sum_eq_single (b + 2)]
        · rw [if_pos rfl, one_smul, ha_lt_pos b hb1]
        · intro i _ hne; rw [if_neg hne, zero_smul]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · by_cases hb2 : b = pos
        · subst hb2
          have hbc : ∀ i, blockCoord cfg b i = if i = 0 ∨ i = 1 then 1 else 0 := fun i => by
            unfold blockCoord; simp [cfg]
          simp_rw [hbc]
          have hsp : ∑ i ∈ Finset.range k, (if i = 0 ∨ i = 1 then 1 else 0) • a i =
              (∑ i ∈ Finset.range k, (if i = 0 then 1 else 0) • a i) +
              (∑ i ∈ Finset.range k, (if i = 1 then 1 else 0) • a i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h0i : i = 0 <;> by_cases h1i : i = 1 <;> simp [h0i, h1i]
          rw [hsp]
          change evalVec a k (fun i => if i = 0 then 1 else 0) +
            evalVec a k (fun i => if i = 1 then 1 else 0) = L'.getD b 0
          rw [evalVec_ind a k 0 (by omega), evalVec_ind a k 1 (by omega),
            ha0_eq, ha1_eq, hLpos]
        · have hbc : ∀ i, blockCoord cfg b i = if i = b + 1 then 1 else 0 := fun i => by
            unfold blockCoord; simp [cfg, hb1, hb2]
          simp_rw [hbc]
          rw [Finset.sum_eq_single (b + 1)]
          · rw [if_pos rfl, one_smul, ha_gt_pos b (by omega) hblt]
          · intro i _ hne; rw [if_neg hne, zero_smul]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    change evalVec a k (segCoord cfg u v) ≠ 0
    rw [hev]
    exact (sequenceable_iff_drop_sum L').mp hLseq u (v + 1) (by omega) (by omega) (by omega)
  · dsimp only [zs]
    rw [sum_getD_eq_finset_sum hfull_len hfull_nd hfull_fin]
    by_cases hs : ∑ x ∈ A, x = 0 <;> simp [hs]
section Certs
set_option maxRecDepth 200000 in
private def tabChunks : List (List Nat) := [[0xc0404202001050018100240400a09011018048040240602202005008008440440200a05001030008300040a0020300104800840004100020400101000804400,0x10408012110010a0008840440c04203021028028440840c0060800905004820014100060a003060008480141800606009048088140840204204005020088100,0x8e00442400a380050a00486000c240121a021050028700c40c062050210480286010410022110050681880c0640600a190410080088810404012120010c01082,0x12814024260121000b050098181040c0063800919001840004480c2030030d01881000c280420c0110a00a81400c1c00a150090580186000c380c2060090c804,0x880888403412082030310080889001c180460a061060028c40440e0123102901840804184020820a0410480288408c0c002190091101881c1840a0820c041028,0x1210028900245401a190390183082804426006780030003880c024f001200001208028741c40a002440091d002840004640c2020111a00488401400022100011,0xd088088c40045002232029058028d0024520063200938022814014f000624029048088541c40c0a20500311005868044441020206104030810184120320200,0x7001068008a402c240021c031010028e42040802a110031e01088400c2c0a2030130200488c0147802a15019098048e400ce000a7002506808858094120021a,0x92090e10280888c00c7402616019090608040246001228051030068c40444a08a090031a0018a81240600a29005128118303840c1c2030230701482808444042,0x800e1401900803870084160e207023040058e800c3c1820400b0c0028b010c140a204015020088000542806a050051400c8441841a0420d08104000880284060,0x4c204602091018029c43040c08210051008098501042201272049050218180249001a390090d80686009418006f0081088029840149002241001070098480844,0x444c06606001288049c4044881020900111810838094100026400b150028c01141a01261031128208501141818203029010018981940a012410a10081480400,0x303440600668061038109202040608218009310508141a4160c20e0031402482c204181020a021220029043440a02264003160608140042a0e2040b10180c88c,0x88c00984509013041620904044e81e207001150228442040a002480031800a894304100023806105800858014e8012330410901289402c6400234009340708,0x260022c0450a80a8c40540214206011388608240146a08a190113080a8d401c30002250052481384c2284808820d1a4061820c00d14832824304040025200534,0x405468006520a1040328340a4100860c04908848804014a800a6402134002910024840323108901802944024a20a207025110230441058322200d00870828004,0xa0052e01308a1202609042083c630502981808c44092190191907880c0041600a45031118088d409023088110c16408401142404c12084106826260113807082,0x24083403390218382440a12202005260088cc28412082440450a021848034e20d20a0010381288811824082c55028029a4024861820a069048048ac014b00127,0x9018069e4144040126a00d1c0098c80945201a4902611424048105842280b1028049283c40a01258081030089c812402042410250080382000cb004e2304a120,0x84410820d08c0800e3c025090430481058281184410860b0e404022530a101062814004c40e6060630301488c1141208410480e3401121042824054420124905,0x2204609020d2242602254019218088d82242204c228281182410820f28414032330033102304a12026082c3508c21041270838058350502308821041e1a82811,0x8810584226049098128881182408820d11424048210416248680940802a0a08410820b09825110110416059c8005020482184408820b0d41408c2104161304a,0x902304810582a1184410860b014d802c1a828118420834012a0049a4024a4082190430d01088c104381820d0810a0019102140a02a1a0461104208341505043,0x834a106050810054e20062e03505023088105842250391181383018c1c0820e013010019e80d8150502308821041e1304a22024082c2404c2208430580674045,0x90150d0220841058820d035128298581243008a010311300381009c2611424048106842420810901304a22026082c0b0101184410860900dc004c22848118220,0x104160b86c0a828118441082110147a04c1288811822083441288029543a41200a650d10381308a09844082cc90186482c084c81120b0112280592800c901120,0x100c9880ac1402a240450e8058880a4520023002d0481302a0a08408820d04c440122001408c1210410580642001420648240942410c110416488181142408c1,0x80409c460942404c1068063e0270984509013041a1304a2204609022083c112187081c1d40a02e1b02a118420834e9058228100c44406c0a848118440834430,0x681182504c2204160b06a11842082cc5068328300944404c2204162304a0a02410820d09043048210416108b00541408c2208430682a12046110421834810e09,0x161492400c8c042450450901308810580e2c0071c0119281442806224051090288580944404c2204410682c0a8282184408340b040118a80942408c110c16019,0x262011408029f03c40c12204035050220841059860a0e10681b02a11042082c170583508821041a01950058350502308810692213041210018d8098450502104,0x86040430a02486c0d42404c2208410690a110430e01302a0988408820d04c6c0462401404c420841058481182410860b094440482104162884c1101208410482,0x2090c224141920a00326006984118250901304821041e0b06a1184410820d0444e042620033200b02a21042082c0712024808134320263404b05014888094480,0x1142404c220441078324218915008b10014f2012e2001250059e809c460942404c1208410884e2304a1202609020f1043410a150460942404410582a550153a0,0x120220834460942404c22041a069a40145a02c1204410860b0542408c220c16288440902208430484a0a026090820834250501310811041a1304811842182c26,0x3221001130218440882090d81509023084106892120110b8128840541408c42044106852210150504308821041a2202609042082c2142001928015e004e2304a,0x10684c2284808820b2044204a4908500822046090209058350882104162081c0a4d2016380113282304a09042082c49250119300543408c2104162082c114300,0x88211004d00066a0250904308811041a1308a1204609020d3440c02a450153280a9d43a40601a510093c82384c1282609042083c99018428c40984509013044,0x10584626025050420441058462c0150902308430590a0d0471182509013048107822941e10700b82c1a8281184410821101cf8006c20032e01384c2284809844,0x41068262400b0801282811844182c251101304821041a0a0841082090901310811041621858085040068200141004bc00344208c128260904208344408c12084,0x820d10c30096120460541408c1208410788a120240824250902304830588a0984410820b0d42208410488a1c034088210412128282182410820d0942408c3208,0x228019b012c3406a1182410820b118250502304821041e059a800ccc052430c50882304a09842082cb10380b06a1204611020d098450482104161308a0a02610,0x22820094c00496809c46094130416448680448c022560133a02304a12024082c170d81509021041a04964024c608e1302610820b0048604c0a86811842083425,0x20824260902208430582c1204611060b00d70002a80f143838a1800da006e0b02a0a046110420845e105050a0800dc8242090215100c02e1a84410820d484080,0x1041a11a18015e806c0a84610820b11023088110416229240d8350502308821041e728340d02308410482c1a82811042083425160068a004c220843048860902,0x210c1a0a02611082082c1d1880a8480984420820d074220422002508c210c121a04611042082c23140808080156204e1182410860b4042820212027098251101,0xc0a84811020b0c44202a12066110420834260501310811041a0a8280988410820d058150904204410682a0a08609042083415050430841058222002509013088,0x10291580b04611042182c630600a8280984420820d058150504310811041e230241082090541410c2204410682c12046110221834291501b0481102091042c06,0x10460941408c10584c22828118240834450901308410582c1a84611020b0984504c1208410688a22026110220834d10a8228480984408820d1101308410488a5,0x84a6c021260608441181408c120841069520304504c21041219898118230441048466a021218488542442208a1204408820b084d208c0a04410820b064c61921,0x204410582e0b06a12042083419288029641149808c1204408820b098450901308810688c228480982410820f064e204c0a8280988408820f1142408c12084106,0x189140543404c2208410684c1288809842083437058150902308810784c22848198440834261102204410580a75026094240c821041a1b82c11844082c160544,0x826082c261144408c1204410784c12828098840834a90500b02a2182410820d0a4c602c1208608820b3940a0f20304709814084105822520271182504c21041a,0x420845810481384c22826082c27118251101304410784e1308a08820b0450804e2308a1202608820f00cf82420600d788039b005c360502308821041e2384c12,0x21308a0a04608820d1642602e1184410860b0942404c210c160b0482182410860d0582404c4208430686c0a8461104218342508c120843058500b02a1a046110,0x1304a22024083403580e080c6041402c0a88609020b1048a08a450a50681382a1202611042183c170d81509023088210c220b84a0a04611042183c4404c22041,0x2202608820b01c600281188408820b0840004a1202410860b0942408c1208430684a0988408860b0941408c1210430684a0a046110221834151101308410584e,0x588a098440824460941404c21041a220460882090981508c4204410682c1284610860b114140882104161282809082082c25168128281984410860d0144004a,0xa016520293401384c0a88809824083c233600b06a1204610820d09823088210c161b02a1204611042083c360542308821041a448640845208e0c015050420441,0x2610820b098450901304810682c1a848098420834890904c84c1182204410486c12046090420834360542404c2208410784c22828110220834c10c0109841442,0x10a140470542408c11041a129a01182508c1204161304a1202610860d098150d02208410684c1204608860b0541408841041601938058150504308410684c228,0x22120850c80b02a1202609082083c097081388c09842082c193080a82821824082c410a82304a1202611022083c160541408c42041a0b02a0a08609020d02476,0x20240400800a014088110040000300600700c0080200200200c010080120040000400400002005008000010030040040000600c0100200200400000200054a21,0x600c0340680c81902604c0b01603606c0f01e0200400b8170380700680d00200c0700e01602c0a01403a074038078050080780f00400c090120140280000301],[0x200004a010010030001582b80200201c030540a812825048090148290500a0138270300600180003e07c0180204c0981082102a056000010060041102204608c,0xd81903200902c0a80106a0d60000300001a020010040280000f06e0dc0001000203c004010400801702e0020580000a0020380000b018002000028040020080,0x1c003008010190660cc0140107e0fc004020100080001b00301a024000620c4248490080081d03a8080080081100a0000a0020010141c0380720e40000d06c,0x640000709612c00c090020182784f0000441d83b0780f02384780c0002c058080100008170040242104205e0bc0200105a0081e83d0400042304607c0f80,0x48008220821040000800609809418004070000130680d0008130600c00200309c138010210020500101a0a81520080e80200e0000b0000a0010180020781602c,0xc0180a00800809000054054170a614c00009006074008040040780a41e00407c0140808610c0182280b0042805000003802c000000740140008a114288510060,0xc81900040300500c008250ac1582a85500101c01c00023048030010000d42604c0901220480209a13600c0c094128000040b817002c130060900080c05a0b401,0x800c040de1bc1a00101900001c1900f0000880180004000c070a414800c0304600e0081701f06a0280001a0000c0010ba1740002901e0040100503b074038020,0x46000028030040100182100403a0200d013054160000000600100700405039873002020044020e41c82f85f0540000341003d0980500000602203c0200005,0x10500c0020210940e42300007c11c2d8040640182502b0040340101c0060040a022000338670190b00180404e004220440020ca0001b0050140140601b088078,0x41f00d0100080581b004074200bc1784588b80e00c01c1602f0902b8020000b80081a04800c0cc2a80400c0101700201e01802002076004010c01800c05401,0xb04e0082c8590e01c02d85b01a0080200003600400039028004328650020ce0101803709c0d0000070080084301707c0e002005010340680520080102b016004,0x803c1c004056020078090043e87d0c4188120010c618c490920450b82b8570040981040180001c0301100001400017002042020101122240500201a0280082,0x18301082103b0760040880003a02a0220380003a00c090000120080003e0020840a40280d0002347415a2b40205e81702c164000e81d00602802400c00c08046,0x801034060f911a2343c0780ee1dc10c328280080b4280000d8038398060040681000607c00c2080c0080080b02e04c004170120042800b03200a034060d41a80,0xc4348690510e44c0980081e81343302c04c3686d0020fc0300c0000800d42b0270a40381c80506c0603a05600a0100a03c0520281700302a0140802600200006,0x81603f0d4308610540060101a00109c0482700006807000040008094000001ec0ac318060000580080a04e1242480402401807002062000058210060340a0e21,0x60ec4f09e1742e84008000606c0104500c0084608c0600081543d0000c00202e0020b40300001a00c07c0080e0060381901f0040084a13626c530a60040be00,0x84e89d1d23a40205800a008a20090dc1b8060020340083e07c02c0040002a00e0301282200402c0040f02f0140c01902300604c0200c03c0340d01b0004788f0,0xc2075190018318040101080110620c2100109c02816c0280a038060038060903d87b80a00c01c0600503c0e000026004038088100020001300d0140e8000cc19,0x149ea04ac01f30e606f46692992890a2063266e73d39a49e126ce5892e7240c68c4a34630c42388e8c791ae9e69e24ef4ed13ad3a49ce9ca108a0018a314610,0x52e4ee4554f71e0001405b71b716b89b872e16e0d6ae676092491c48a486090667447e47a4e3ce0a5765b4119f38a18709bc5a830b1960c901ac32e70ee0599e,0x1810a18bf80170188bec54a31e31484b9b735134f23240408878853a15cd36df46976f61a4dd28d1cd14002705bab1b115ce9a1868267eaab33d1677736b99b9,0xdb5b5acdaa85a9da8ad3ed34aefb4b118845e45a18b9b50141121420a07c20a66cc8ec2f284d005417b13e47246e012c01e11a919a4a66fc9bd9794ddcdc8183,0x7747508e68e246f46d11ad1a48ce8ca046346119cadfccdc335b151999988a7b32f5a4dbc96ef6eab47b7300cb6dc51df6de5b6db5ada6d9c5b2db1ad86d7cb5,0x1a2da24d0ed0a341b4099fd9f433db3c99dd9d4673671337b368066b669250927d27449b49924ba4a8493491247a468916912487485048348123fa3e88f68f24,0xb2dae6d57031b4db44d9ed9a0d96d926c76c51b0db04d7ed7a1aedae4d6ed6a359b589abdab40d56d526a76a51a8da84d3ed3a1a6da64d2ed2a349b489a3da34,0x729393b928e46e4271f71d0e36e327177151c4dc44e1ee1a0e16e127077051c05bfcdfadf61be5bdcdeade6378b779bb5bac06e96e7372b718dc2dbe6dd6db0d,0x13a7ba689af115914935a44e2259ab135334e223989028c0ba8bb837c1bb0de41282e88bf74b7493a3ba28e86e8273f73d0e76e727377351ccdcc4e5ee5a072b,0x7aac53150627672b37b352ccecc565f65a1657652b273112c96c8d64363e2c76c6c44298521f09a39574d0ccf82e316e02b8106b1431720b988c82a4b1975375,0xa65664c0928b5a1e45a403484cc1b886716f10f019c14a16681b02da846eaeeaa1958ca4c9c05a82e4c94c8d51264218f98ead16d04101ea95b3f18d98c862f6,0x7ac36b9c2c2ec2461b60e582d818c2ec0457fd7eabeebe4af7af5579d788086664528a42e10ac98a62e61c076c57847e2cc01661962c487486c2034058cccccb,0x4baa2fa2e916d16422ba2a914d14444d44b224a23805681240a7042111513c88688221fa1e90ed0e421ba1a90cd0c442f42d215a148213a12ac5c61f566576d8,0x4adbad956bd6a8569d68882d2364121038c8a5ce5c4058e5bc84c09b03281658a7481cc1884652c02a883c8352ff2fa4bdcbb859c04d0034456c5582ac082011,0xac8ab81262aa40b272007e13a40722a94d96b012d32ce8810af8ae9046061965307a8b22951474ce60aaebac900c0eba46025fe17ed728becbe4571d70ab7eb7,0x17b8bd6b3c0bccbc45de5da175d0ba956b2c174973aab4b942e3ac7170d6180b7eb0557f57a55dd5c8b76adc1008ff87f658c4b0cafa274142243ead4c2415b0,0x85fb5f92fbafa8be6be25ef5ed002f5af4979d7945e35e12efaee85db5d9210907d07420da0c905d054413411207a068205a04901ca3c4054032009ff83fd3fb,0x92d924c8ec8a321b2098fd8f431db1c98dd8d4633631317b16818ad8a4c4ec4a311b10987d87430db0c985d854613611307b068305b04981d8146036012ffafe,0x4a9ca8840489714b0428002782880a653ea5d98d984cbecba1132095029b26a2f60fdcad854414f89b41d81fb2b2cb6cb2657655194d944c9ec9a010d0eb0395,0x5c178a2c49903280b20747ce51c292012851e21c1220432254b6cb645ae5aa01e550e5a6aaf2d10b3eaa54a754a2a8ea8553f53a54dd4ca3ec07dc7d52132aa,0x7d67d21f3e02af44f941f19f08f7cf743db3d916681659648b1cb142c32c1549d488a8fa8d485a3cc7c424047bc3db286483ca0a4fc7ac05d8f4c9ea4ee52400,0x1a7f49981dd92f496c959062022c4fe13c045079c46a0b50574fa7f27ee0f3879478c005f1e11df083820c83f88f9373f53f31f89f78027c33e24401eef4cfb4,0x23124239e91f91d04bc4b407789984c61b408d88b1db1d70001c048413c93c9284e413586143e89d8beb5556650afd46a57a15d8fc8ae4adc15a959aa16a0ca8,0xab3959558c56155f2aeaad85595571eb8f54f4c1e8dd18f3cf343cb3c91e39e281589578ab69e4a772ab53acc6802a92a7539d3894df4daa6ba6903aa3a61d19,0xab662d8ad796b56ac0038ad4ad3969568c5a159f2ceacd85995972caac98b22b1e58d58b05895872c2ac18b02afe57d57b0af2aee57557315c55bcadaad602b4,0xa5f52ed2d838b1f20e1c89a444704048c4a50f624e00d94b2ba2b9e5cd5cb039a1cb161072471d23322e03fe1c41eab92b8e5c55c317056fcb7ab7616e56dcb6,0x406f62ec1b60d50f7012e1d30aa01e800907587f1bf153010f21a73ebaaba6152816e039e1ad07a8892a32a114fd3281d929d14d94c852f41e9e5a630002ba61,0xd51bb43a8409c0b811e414f04efc77a77621dd0c61ae0000800e77374e3b73b50ecee8476275e0eb4eac7537921d39d28e8ce840a54a4d4ae5224f1d28a93e93,0x9458a24a1c2859d1141d258149348ea45a4329066c547f47a28ee8e43728e51b7036b1da8d38e1030c46c42483ba2146ce8dd3dd75c78611061c2080703b0738,0xe1c29c1af0ce040a049fd467462517d16a8ae8a40a27a25511d10943f43aa1ba1901028391af1ad47b8d8803e88bc7fc7e802f001c81183ee17c1b30b6044946,0x4ad4a4527525291a90851f51d28da8c8a2ea2a513511050f50d285a848a0ea0a50350109fe9fa4fb4f90e74e6c073272e3953930e46c4c71e71a0e2ee7c71270,0xeefa77b7791ddddd4ee6ee20edeeda76b7691d9dd94ec6ec21d7dd74eb6eb22a9aa882a7aa6952d5245475452a1aa0853f53d29da9c8a6ea6a5335310297a969,0x34f96f923e3be29f0df043dfbde9eedee47b77b53d9bd883d7bd69eadea47a77a53d1bd0879f79d3cdbcc8f2ef2a7937910078f78d3c5bc48f0ef0a7837810ef,0x10b011e2121c601a88692717ff7fd3fdbfc8feefea7f37f108bd23d46ac2260888d4bf7bf69fadfa47e77e53f1bf087df7dd3edbec8faefaa7d37d100455f3df,0xc4fccfb866d1d71d20033639c67c0d30c5004d02b06633a4fa4f605f813cd0aa84c9dc275a11506d058273a09503d0294074029eb9ff01a71a50d1c6083431e2,0x6fe6fa37b3790dded0d8078022ffeff57f66ea5fc9b9afdcdc42fd6fcd7e37de1b7df6afa6f9c5f2df1af86f7cbddbdb5ecdeb809bc9b531e4d6134933a7f67e,0xb3a68d9081801d8590af0ca8c9a37636c003310585d036804375294700700209944c64c24facf9a7c67bc4f692f84f51be32e08430c142986383331c60d103f8,0x74d6cbcfbcd1ac9ab80355bcb5e3de2972e6a6bc1bbf177b776bb9bb72ed6ecd76375e175b75625d12d92c93d334a2579e702559814f0cef93bb3b69d99d713a,0x4dd136d3649ae9aa134d34499e99a265a64931d314130d30497e97a25da5c92dd2d4259a5892bd2b44ab4a9253a5280db4dac6d26ce1b29b18d84d7c5ead668d,0x640dc03e9c69c24df]]
private def globalHTree : HTree := buildGlobalHTree tabChunks
private abbrev okE (cfg : CertCfg) (st : List (List Nat)) : Prop :=
  ∃ o chs, runOuter cfg globalHTree o st (BReader.ofChunks chs) = true
private def q0 : List (List Nat) := (collectIntervals ⟨9,0,false,0⟩ true (decodeLehmer 9 0)).map (fun v => v :: (initEqs ⟨9,0,false,0⟩))
private def q1 : List (List Nat) := q0.drop 1
private def q2 : List (List Nat) := q1.drop 1
private def q3 : List (List Nat) := q2.drop 2
private def q4 : List (List Nat) := q3.drop 1
private def q5 : List (List Nat) := (collectIntervals ⟨9,0,false,1⟩ true (decodeLehmer 9 80640)).map (fun v => v :: (initEqs ⟨9,0,false,1⟩))
private def q6 : List (List Nat) := q5.drop 2
private def q7 : List (List Nat) := q6.drop 2
private def q8 : List (List Nat) := (collectIntervals ⟨9,0,false,2⟩ true (decodeLehmer 9 90720)).map (fun v => v :: (initEqs ⟨9,0,false,2⟩))
private def q9 : List (List Nat) := q8.drop 2
private def q10 : List (List Nat) := q9.drop 2
private def q11 : List (List Nat) := (collectIntervals ⟨9,0,false,3⟩ true (decodeLehmer 9 92160)).map (fun v => v :: (initEqs ⟨9,0,false,3⟩))
private def q12 : List (List Nat) := q11.drop 1
private def q13 : List (List Nat) := q12.drop 1
private def q14 : List (List Nat) := q13.drop 1
private def q15 : List (List Nat) := q14.drop 1
private def q16 : List (List Nat) := (collectIntervals ⟨9,1,false,0⟩ true (decodeLehmer 9 81360)).map (fun v => v :: (initEqs ⟨9,1,false,0⟩))
private def q17 : List (List Nat) := q16.drop 1
private def q18 : List (List Nat) := q17.drop 1
private def q19 : List (List Nat) := q18.drop 1
private def q20 : List (List Nat) := q19.drop 1
private def q21 : List (List Nat) := q20.drop 2
private def q22 : List (List Nat) := q21.drop 2
private def q23 : List (List Nat) := q22.drop 1
private def q24 : List (List Nat) := (collectIntervals ⟨9,2,false,0⟩ true (decodeLehmer 9 162024)).map (fun v => v :: (initEqs ⟨9,2,false,0⟩))
private def q25 : List (List Nat) := q24.drop 1
private def q26 : List (List Nat) := q25.drop 1
private def q27 : List (List Nat) := q26.drop 2
private def q28 : List (List Nat) := q27.drop 1
private def q29 : List (List Nat) := q28.drop 1
private def q30 : List (List Nat) := q29.drop 2
private def q31 : List (List Nat) := q30.drop 2
private def q32 : List (List Nat) := q31.drop 1
private def q33 : List (List Nat) := q32.drop 1
private def q34 : List (List Nat) := q33.drop 1
private def q35 : List (List Nat) := q34.drop 1
private def q36 : List (List Nat) := (collectIntervals ⟨9,2,false,0⟩ true (decodeLehmer 9 5661)).map (fun v => v :: (q35.headD []))
private def q37 : List (List Nat) := q36.drop 17
private def q38 : List (List Nat) := (collectIntervals ⟨9,3,false,0⟩ true (decodeLehmer 9 242666)).map (fun v => v :: (initEqs ⟨9,3,false,0⟩))
private def q39 : List (List Nat) := q38.drop 2
private def q40 : List (List Nat) := q39.drop 2
private def q41 : List (List Nat) := q40.drop 3
private def q42 : List (List Nat) := q41.drop 2
private def q43 : List (List Nat) := q42.drop 2
private def q44 : List (List Nat) := q43.drop 2
private def q45 : List (List Nat) := (collectIntervals ⟨9,4,false,0⟩ true (decodeLehmer 9 5167)).map (fun v => v :: (initEqs ⟨9,4,false,0⟩))
private def q46 : List (List Nat) := q45.drop 4
private def q47 : List (List Nat) := q46.drop 4
private def q48 : List (List Nat) := q47.drop 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c0 : okE ⟨4,0,false,0⟩ [initEqs ⟨4,0,false,0⟩] := ⟨2, [[0xf400031800003]], by decide +kernel⟩
private theorem c1 : okE ⟨4,0,false,1⟩ [initEqs ⟨4,0,false,1⟩] := ⟨2, [[0xc3]], by decide +kernel⟩
private theorem c2 : okE ⟨4,0,true,0⟩ [initEqs ⟨4,0,true,0⟩] := ⟨2, [[0x3]], by decide +kernel⟩
private theorem c3 : okE ⟨4,0,true,1⟩ [initEqs ⟨4,0,true,1⟩] := ⟨2, [[0x3]], by decide +kernel⟩
private theorem c4 : okE ⟨4,1,false,0⟩ [initEqs ⟨4,1,false,0⟩] := ⟨2, [[0xf400041800023]], by decide +kernel⟩
private theorem c5 : okE ⟨4,1,true,0⟩ [initEqs ⟨4,1,true,0⟩] := ⟨2, [[0x3d]], by decide +kernel⟩
private theorem c6 : okE ⟨4,2,true,0⟩ [initEqs ⟨4,2,true,0⟩] := ⟨2, [[0x23]], by decide +kernel⟩
private theorem c7 : okE ⟨5,0,false,0⟩ [initEqs ⟨5,0,false,0⟩] := ⟨2, [[0x95000193000307237960000cc00009800003]], by decide +kernel⟩
private theorem c8 : okE ⟨5,0,false,1⟩ [initEqs ⟨5,0,false,1⟩] := ⟨2, [[0x8800001800303]], by decide +kernel⟩
private theorem c9 : okE ⟨5,0,true,0⟩ [initEqs ⟨5,0,true,0⟩] := ⟨2, [[0x1e800003]], by decide +kernel⟩
private theorem c10 : okE ⟨5,0,true,1⟩ [initEqs ⟨5,0,true,1⟩] := ⟨2, [[0x35800003]], by decide +kernel⟩
private theorem c11 : okE ⟨5,1,false,0⟩ [initEqs ⟨5,1,false,0⟩] := ⟨2, [[0x2200018688000f9800323]], by decide +kernel⟩
private theorem c12 : okE ⟨5,1,true,0⟩ [initEqs ⟨5,1,true,0⟩] := ⟨2, [[0x82000063]], by decide +kernel⟩
private theorem c13 : okE ⟨5,2,false,0⟩ [initEqs ⟨5,2,false,0⟩] := ⟨2, [[0x6b000227ac00059800073]], by decide +kernel⟩
private theorem c14 : okE ⟨6,0,false,0⟩ [initEqs ⟨6,0,false,0⟩] := ⟨2, [[0x65a54001e4f0d2169fe8001f0c003d18007834bfc2c000c9de73078001530000268bc63600010c00011800003]], by decide +kernel⟩
private theorem c15 : okE ⟨6,0,false,1⟩ [initEqs ⟨6,0,false,1⟩] := ⟨2, [[0x1530003c18010830bf7800064c4800001800f03]], by decide +kernel⟩
private theorem c16 : okE ⟨6,0,false,2⟩ [initEqs ⟨6,0,false,2⟩] := ⟨2, [[0x48df48001918900009345faa002a8c4800431801203]], by decide +kernel⟩
private theorem c17 : okE ⟨6,0,true,0⟩ [initEqs ⟨6,0,true,0⟩] := ⟨2, [[0x4a800011800003]], by decide +kernel⟩
private theorem c18 : okE ⟨6,0,true,1⟩ [initEqs ⟨6,0,true,1⟩] := ⟨2, [[0x9522000007e800033]], by decide +kernel⟩
private theorem c19 : okE ⟨6,0,true,2⟩ [initEqs ⟨6,0,true,2⟩] := ⟨2, [[0x485d97c6800011800073]], by decide +kernel⟩
private theorem c20 : okE ⟨6,1,false,0⟩ [initEqs ⟨6,1,false,0⟩] := ⟨2, [[0x479dcc3f40009cc001198001b38d9852c72d05e33ebbf268e4000a4dec001098d0001b3000326c84c7a3da000b4cdd5a7a000273cbe16002a8c4800491800f63,0x350902208430544c3f4000bcc00139800193f4000d18d521312088eb000706000f0c482a5851c79748b8011e00104e7c001c980031344000c8ef3ba53ea2f797,0x5e7229f51cba3cec]], by decide +kernel⟩
private theorem c21 : okE ⟨6,1,true,0⟩ [initEqs ⟨6,1,true,0⟩] := ⟨2, [[0xf97f21000193afe088000d1800183]], by decide +kernel⟩
private theorem c22 : okE ⟨6,2,false,0⟩ [initEqs ⟨6,2,false,0⟩] := ⟨2, [[0x35c179ac396d0000e98001a3b0f37de3d800cc3001f868860735846bfc000e980034344302f9dbffe00254c005618004e3]], by decide +kernel⟩
private theorem c23 : okE ⟨6,2,true,0⟩ [initEqs ⟨6,2,true,0⟩] := ⟨2, [[0x77]], by decide +kernel⟩
private theorem c24 : okE ⟨6,3,true,0⟩ [initEqs ⟨6,3,true,0⟩] := ⟨2, [[0x7b0e0003870ef4000e18001a3]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c25 : okE ⟨7,0,false,0⟩ [initEqs ⟨7,0,false,0⟩] := ⟨2, [[0x13d76791b67c00158ed0001068849dd1b68000430c60f000a0600008f2ddc31144a390b08f00518600030c4bc053a9d76ea00a28c557a00030c00031800003,0xb48e8407760ba9800bd0d97c1c85d8842a8fa00b8cc016b1802d03f18d8a16bf40001271b4e3801523e178de36001e4c4bf552e17ebc08001bcd83c0034980,0x1a20e18a200b4ce50ad005a27ef0cd09e087864016d1b2f8390b4f60f006406]], by decide +kernel⟩
private theorem c26 : okE ⟨7,0,false,1⟩ [initEqs ⟨7,0,false,1⟩] := ⟨2, [[0xb3e447866591009c8601684f1070217acf872000143f02400580c030c1de725d8f540f3220d08002dd34bfe8007a30ce7c14aa1005c6344016b8c02d11805a03,0x1968b0df97fda352c280214300c327e284fbbef5e45174800c69eb00d20601860c84]], by decide +kernel⟩
private theorem c27 : okE ⟨7,0,false,2⟩ [initEqs ⟨7,0,false,2⟩] := ⟨2, [[0xd99806a830b9697a9fe9a7f588004b354cf000080c4b14a8d30040998d006a8300b407e1df2edd79e0090676ed12da65f4802469de7006183f403541806903,0x54cc21eea75807fb300c30689dbf08f5f0]], by decide +kernel⟩
private theorem c28 : okE ⟨7,0,true,0⟩ [initEqs ⟨7,0,true,0⟩] := ⟨2, [[0x3d071afb400010d2a00004796a20fa8400030f2ef3800301800003]], by decide +kernel⟩
private theorem c29 : okE ⟨7,0,true,1⟩ [initEqs ⟨7,0,true,1⟩] := ⟨2, [[0x242e354248de23c00059a21a0001e697e6aa5e5800003cb4400070f5800173]], by decide +kernel⟩
private theorem c30 : okE ⟨7,0,true,2⟩ [initEqs ⟨7,0,true,2⟩] := ⟨2, [[0x9c7f0960d46885000306950001b30b977de6aa5e58002137560006c7e8001d3]], by decide +kernel⟩
private theorem c31 : okE ⟨7,1,false,0⟩ [initEqs ⟨7,1,false,0⟩] := ⟨4, [[0x400200c003d18d5d7faa39e6d13e76200dcce4af1fe00d50dd940ba7a2417a2419c800710ff544802231867492f53fd123c01ad9891a804853c0001a71805b83,0x20cc88d4fbdebe6cf800be30010e6001e4d178e9596af00bd27e8609235b6f97d8e33a272ecda0013c71de223cc00310c00431bcde0bd3fd00e5ba40020a63,0x70684b8403571fa00234d17492f2e9053677880022cc308400da9d8f1d006ef62e01a58ed0a633ef34dd400479fa14b7ddadbee98abef0541408c42084306462,0x45c3000f41a212756c4aa2003e0fef31b0ab2472d84034b18013a300d90697da056803dd882fcbf5109e7a00288da0589e9685fd001e63001226241448d6be7d,0x16e4c8412b76dbe5f638cea5536800581c77888f3000943000f46357d3fc71da2000843c6fdbf96001f8c003c1da62cfda3400f71fab65f3e1e42e7a0023e659,0x1e9a1240aa801e94c003c9bab0d7865d1caf1209afa800ac3f4003c18958441fd5cb22f77c8984003d1eb9ae0f0efbb65e81001d4600310c01369de774bf95e0,0x7a110ae8c13a001e261448d6be7d7]], by decide +kernel⟩
private theorem c32 : okE ⟨7,1,true,0⟩ [initEqs ⟨7,1,true,0⟩] := ⟨2, [[0x15fc11721057e1ff58007f3b4003d9f044786efe15fcd1000f8796001e8ebf9082b1afb4001f0d2a000f478f85689fc28007f3813ac003f1800783]], by decide +kernel⟩
private theorem c33 : okE ⟨7,2,false,0⟩ [initEqs ⟨7,2,false,0⟩] := ⟨3, [[0x77c061f1e58025a3e12a5d3d332ccbf9f1fdb403c38fa400968ebfec355a952fd6b019e46032c0c867dd59848ef8022e3e97e7fc35805671c95ac05c7180b5a3,0x4000480d2e4065a1bdebbe5c75a018a46f36be6fbcd3026eaf6003f0c062818d774985dc825a00300761d5984a1000eb064202dd0f84a94cf662fe517f27f3e2,0xa47caf5dfd9a970b80eac30b3facd4003f9a2611aa105a002726001f8c6bb1b61770116400c09f861e6a6cf3005d1321016b876085ec8469fead6715c2ce30d4,0x64d99017bc689de2b2d00b7437792ba51df7788b400e5cc05b91d7b20856af1d7a5036a57f900f8630ad001301a55a9911d3fa8a8a6e905fa7400200c00421b4,0x4244f41505023048410c1900a8481182420860c8c72927a04a1204611060a8b7e4003]], by decide +kernel⟩
private theorem c34 : okE ⟨7,2,true,0⟩ [initEqs ⟨7,2,true,0⟩] := ⟨2, [[0x822e08fbf83d3974cf4004298007f304390b9be821c01dfe60006d47dff5d580082330200200ebc10e02ef62e8fbfc6b7a9bbe1a8800218f908004298007e3,0x135d5f35d6010e]], by decide +kernel⟩
private theorem c35 : okE ⟨7,3,false,0⟩ [initEqs ⟨7,3,false,0⟩] := ⟨5, [[0xb84811842182a38405423048210c1504e9fd62f0026470900254697d8c06c7468007d1d8a6f834d351d9f34bdd8ad6d2004dced0010a6355908004618007f3,0x9a19c210d388c2a8e889d8470ce108de7001a66aefcecc9ac09fde5e96002e8c006d1a49d53a767711ace80c586e0b048118441832321018170d82408c210c19,0x420d78d85581163108e19c2107386c3290891864d0ce108ca84e1b0aa42026210c238420160542404c2210430741ce1b42a422a72134338420e70d8652115390,0x8408e6b0ab222a63934338423d0942404c12104306418e5324a221a63914278420009b1fa00528c6c0009c9800893f7537db8fff9d508ae1b04a421c6190c278,0x6d0d41408c2208430646936d3047198150d0e3208913c2101b8ac6a88891904289e1080d81509023088306408e0b02a220c6088e0e811c96054c404c82184f0,0x531083048613c210239acdac8839aa4d0ce108f42404c12104305418e5308a220e66914278420005f1da00348fd0118ce6e02d002da7c1ed8ce6bcdec26ad178,0xc0495800c13a763fbe53a0d423088210c151de20b1047198c50d083388913c2101b8ac2288841a44289e1080d82408c220c1502382c2288831022383a0472583,0x8c6290869884509e108e909c46114130c8611c1d000214cde1402e841a04611042182a3bc496004c8c00a91800823af799eb825c3467d6534bda036df720035c,0x8b35f428e7bb15ada4005f9f834d0ee80089379b5f36843ff3a1a84811844182a0e70d8b521153909a19c2101386c1a90809884308e10809013088410c150338,0x7404e0b14a1a246591c2984236709c260941408c1210430840ce530ca1a046390c23842027098650d02308430740008931d638e816002e8e1c002c8fdd02d2d,0x23b3e9b7fd7b18ee801373f400429d820503d3b388c094c5e001da614021118008338e689b8efc4f9444b3248efa0b82c0a84811844183a02705825110630847,0x3b0eebe800fa3457f2a48e5cfbc6f1bc0092ced87003823756387a362ae925ccb3a70581404c42084306433a76137800ea34ae3ac757bd0011070261c95e1cc,0x218320170902208430540c0a84809842182a05d3bcc00528e9c00508f9dc007ecde61a7eb1d7ee50e74e0b0282182410860c8e74e6a2c00588fc17b0a4368010,0xc24088210c1501d4150901308430540ba7f69e001323a70012a3e77001833e1de9b98683552d129d3b3bb58f22eeb60dc160902308830646421682e1b0481104,0x1c33842311b001a6710e8b3235027f797e5800ba3001b46ee0020ce91e9b98683552d129d3b3bb58f395ed8370582408c220c1919085a0b86c1204410860c805,0x841ce1b0ca9210619343384232a1386c2a82841884308e1080581505023088410c1d07386d0aaa841c84d0ce10839c361955420e42686708434e230aa8a0e761,0x41408c210c151959f001a479d001946f2c0042676f20c4cb604b190ab801653d600ea8ed1cdf3bb20d389e2b86c129c841864309e10835e361556480c4238670,0x370ddc00449c94c360753731ff1592c903608c220843054778b5ef82dd906e1204611060a80902308830445a0b86c1184410860c8974f882a0a04610860a809,0x708402c0a8281184420860e839c368555420e4268670841ce1b0caaa1072134338421a71185545073b08e19c21188d800bb3887452dd4b413fbcbfa6d001a460,0x12364b190ab8015f303e00eb0ed1ca6e619069c4f15c36094e420c32184f0841af1b0aab2406211c338420e70d865490830c9a19c2119509c361541420c42184,0x54778b5ef909b20dc2408c220c150120461106088b4170d823088210c1912e9f840541408c210c1501282811842182a32bb84005d1e7400591bcb000cd9dbc83,0x12530d8f53731ff1592c903608c2208430]], by decide +kernel⟩
private theorem c36 : okE ⟨8,0,false,0⟩ [initEqs ⟨8,0,false,0⟩] := ⟨7, [[0xf54a64868e424400271f40cf1a44aa200120f85b4126479d17000b34c4b532a99e067a8c278285c366ddcf1fff92710117c602fa0fc067a000c0c000c1800003,0x9fadf9df86a23a4400a3cc007a9c6cef6796bd27ddc4871e33cd0058e6183965c9ac24a9bb6fed0e6df526b1c17430c048c1800303c00d7a5a95169e000d8c11,0x5000a87e043887142f400251800303f4ff1db1aaee301dc602a05f9d60225c87e3bb65000326b5cd3d30d5a3a69fc0032660453cd2fa5abda93522d0d79e22a9,0x9d81800063e16cf36b88b3c540a14fce6b3735d6000f0c00241a5596a24388e4843308715f17cd1f9763d159f448e91002a73002da71d6cf66b44a9921cd908,0xeb9ebb6b861bc4000619a8f2bb65aa0a9a9db9a0024c6af5ba5da0004cf859ae0d0299c6ad4a097f00394629225e86b6f0d8baa626c808a13f4b7cb000187c2c,0xf7492c594768b3f22cae4000998000d3a10d76fc02e59a2be68e9601878f10003c6ede8e66de9d66de8516b0002430c1e5f4142fb00228635e385802d63c0209,0xcc004307c2e6c119e8b890673378800043cefff597cf805ec9813b03000046be0d604fca2b75f1fea3fe14ffea758c009818a70c08a61af84d5ac35f2dd4e06b,0xb8013e1346a556f8df8014ac768000837985c88bcede6d2f8c34f43408f00e2c6edea35ec708d2a73fa6f60001c1e200020c6b0263600b48f00149fe86a25178,0xfac2edf1fd000de62e009fcf8135539bc77a6dbd62bd3ec29fb7f0054e71b748d13501f29208974c09d81800013d7f2fb74aadc5500a563155cf5b8d74de04d2,0x7560078264205cbd421547f5f475ea8802b498d637f9642f415ffb06c6c6001e4fef0301d45973b7de005a131ac0800b44e71c68d5445e25366723d7df9ff62b,0x6600a8cc001b9fa2b88bb7822ef97f9d675debe82bfc68738680260300ab6600064fd074686ea7c19ead5b8ad606bc8fd2a94424a000aca71b10d39210a0e8d,0x244cb2f9f4e7ec89761fe78d10603e1aef96b03722c8cbcac8df8e01c5cfc25bbf3e1a2973784057fa5ea55e180969025a4a0108a0a046090421832088114000,0x1a105701da83347fc0783bb7fbb6a14951d42bbffeedff8a0e552be36544c094ccc27629ca10aeb3dd887c0871a0282a604f20c09d818aab7cab91e4d253f400,0x5648e5421f34289a6810541813c33942f3fdcaa35c43d1b6813bc32165f186843c8f0ccd03814d63e6de147d02786604ed8c61a0128864320284e797b8ff9cb5,0x5e6d83ec3809ac130167e34bea3ee3605a08e5081c84b2a5e376183c0ae41813b23fba13ed97741d24b84783c523f3f5a8887dbc6b813bc3514b21f04386b2eb,0x5cd209c4e98e3d75d8f0a3c56bfe037c07f76e0ff610160fa452db345c265b09be29ae4c056a4d441d5093a83813bf365fe9013b139aaaf6bf4b72105c31801a,0x6597936cbe83]], by decide +kernel⟩
private theorem c37 : okE ⟨8,0,false,1⟩ [initEqs ⟨8,0,false,1⟩] := ⟨6, [[0xe97e58654828dc3155fd055ae94d26f9b6814016e9dbc2f120ce00a3b0ec2cb04660eb4cc09d02f7be7000a2a8d40a0e83c636142dd01fa09db0c13b31827603,0x8624be7879b8580aa04d82db858383e7918a04c0e6be03ed06ed0e21be2005acec3cca044ec5eb400049a5ff4016b1e2998191cecd225824d60015e75ada9641,0xb78fd0a7533748ea94ea5482d1d37eac36546b42605a77882aef106bf007cea76014e61a66236f94467748793ffc000c73db01c85ffc6ff2c2f302954304ed,0xa8c0c13b11e5c23ea9ff2337233e353f627f01e6cfe09be612c013ed35809294932e7ffe36be5e50c5e86cbb5802dc3db01c85ff5f35f7f3914bf35704ff3ca,0xfecd55e667d1c0999c9c8031ccfd46a5e1beaa2c7754a4666c0007197b7ccf27ffb40f6eb207388c13b41da5ae89646fb0279cc402e31bb7b679117000006,0xc5ebe4dafa4a61bed7193a0004d3b401691f0b054606cd4c3e300a83df748cfa237d039c87606b14d5ac00167eb2c2f7f027fa6ec425e76703bd1cd100030600,0xff91c8a3af9a40fbe000c877debedd1748058a9eb05a0060a8c0d107f572c8bb1731b3a013b03bee0ccc0f8582a30312bae769f50603ac32b5edc0a7c1caae0f,0xc88cf410de1da8db6ae6be73f9194ae11b7000642609d84c15191f8e78bb2367c24a850d90ced8073d3b7d62b5ce63f391ec015a98d780107c74e7cf7c755535,0xd8a12223aff540483182a3630546064222a3cd514f5c4cf5df600330f5ce415f76001427e866b503cdc358aaad7b7045c8609d84d532d686f95061541864abe1,0x5c04839800003054647d2452aa84f3f8bd36cb928bbe75c00260c1c19f01b2f8ae7c714119d9c1fc1849a40f000487cf57eedd965e4abe00000d1748032519e,0xa913e80c183f40b411d6bface4f3fdbfb80c8c1a0cf4049a1e3802f9cdcd0d9b9e6d82e6a32f7e223f85fb089195500f78600b18fd9e5eb86402758a69e8cf07,0xf59107b3ca205144e5086a09f67deb0c2baef003cd0c15189cd54bd7e81694a39985e00000721c195c1ca128e5d8823cdae1b1a1bc0014831a0c15cf1182a44b,0x25fdaf37e2726b37c5e01b10]], by decide +kernel⟩
private theorem c38 : okE ⟨8,0,false,2⟩ [initEqs ⟨8,0,false,2⟩] := ⟨6, [[0xb2d08ff5952fba25dfda2ed4cee2e7ec05008c0f261ff58d7a5a580e2135e6da7a22839e07d165000009cdd85116b000003b40edd1c8d82a303f416bc182d003,0x173c07640ffaf4bc7e178d85cb8e2200698d1054fdc3c65e039780e2022bcfd39ed0025c7e3a04b0bbb728f2cc148a7c0c311e20aaa8fec15374bc35463084bd,0x94991800069d8e83591005c06183c91baffd2fffa5f39ce7041467efe5173c07658edffddbff1bffb75777a1e827373b0760a0accb1d06b2200b98ecf3be5fe5,0xeb9c45f7658bbdb0009d068a72027e6312aefae3edc14fa5cdd2fc12e10031070bc845c14281b0782d0e35f0168118501b30d5025828118441822147d0c7bc36,0xd81d6602d0e30cb0157afd8c8646b9adfc44148502bf0780236db3f1060d076ff600117df0efd7df304077a966fbcd30ccc3000883fb4b2e2d446736800263a3,0x27da30cad6e68000180df734555220042cd2fea61ce09f98fa0fe4e2afff15e1e54fad8ee6a0072a66b5f67c358afc057180c356035df7fde405210f5e37e004,0x9ff68886004c0270e6293ae09e9cf5e8b0d0a05a58f0076ffe7c2f802780c16bc1a2c6ec05b0883421e82849f70540c0aa08afa079a800153c4199c1a5fd7cf0,0xf0435fb1cf5db9c7ebae7eb52a6874006ce7f2f39c01a6180ffb359bfa0a73ecdb5cfe0e7802d03affbfe16bfd96ebcb802d7a3b000d64f9e05a027e3fd47fc2,0x9f46cf60523cf1ab1fe34827682504e0022cc261ce00d24e8e355d749d59bc0003c1890d6368dcb1412e4e25f49df26fa09f5cc01131f3c0b404f5f8cb235eab,0x2a303e83586529cf48b7944aa289002ca7d2ef1781c965b404471893d8066bff65dfecbbf72033ccedfcf85f004f3182d7832132edf5ff2ec05261ab5800e93e,0x8a608b50cc11800999c12088857e698d1a3327204eb0019260051cc48d55e73ff8e75e50df41a951007f876f12bf7f3f0a9bfd937fb11a02674f15f030036618,0x45075e25c12fbd65bd74a1bc2003e14d2c691b1b03d1ede6fd2777ebd0554e600874d7c05af26ec152a4b54dc151f61c084ec1e00b80f9e055547f626122cda5,0xcb4abcfb79c5432f01e16a0540d9976d977c321fddbb14fa04510053030000e6a3370a919c29511de89e3d309ee2e45ebf600008f81ce14d9005c476f805802]], by decide +kernel⟩
private theorem c39 : okE ⟨8,0,false,3⟩ [initEqs ⟨8,0,false,3⟩] := ⟨7, [[0x23f0ce7fcea921c111e1a20c68ec0b8f8fee25b3514e22949d49a9104b7466bbcadd4bbfead9bcf2739e7a8bcf52208240ed0cd08625682e263f41704182df03,0x90032675e95748073598957f0bc6ffd44075bf3c07458ddbff9f0be01a4631aef4696ed39f7a7ffa7fd2be714a9fff3952680b709b6b8201231aa25ee07538ea,0x43e312f089502dbebfe2457851ce06920f9e08800697abe14e7b7a4881c95983aff3f1fea3fe14ffb444300260254a335149d704c410afd2a62636eadd02994b,0x5c707c3c3428add13d7267d450120a3612131fcb465d6b4304f6f04e6be986a2806701e218ed0c33d05c4060b820ede792c6afde5298530ad002127896bd6b88,0x240006c273768240e6acfd0609060b5e0c49dbf08f77c35c111c1114472448627ced4200662784006311fa1aeebd1a5bb4ff7420dc724321c07461f40d225510,0xbed0e44b4b004626054fcef3bd435dd173a219915b7c82b9a339ed2f65fe51110b04c673a32c16b093b80e4b7493fc88050130c35ff487fc43ff1159629a922d,0x7b1c1aff0ad30df4c1800489d8e80d100b7862ab1aa472444ac7b35d35d35c05ef8ddf2ff28b9e041c275e689d30d1a7ee16fd1ba0047cd2d2ad4ffc6659a5e1,0x981fd5ff0abfd322800989bb9a2efbcbd003506196311e14ffbb00ef07380966377cbfca2e78034b182e083b7ff1affc6ffedd5dde81ce0613cd86c1d8283d1c,0xf897a9bce0b07c697c4a24dda36b17000971a376bad82c689fc456586d491685c02e22696e8481ce19fa0bf40c16801dbffbb7fe37ff6eaeef43d023347635b0,0x465803a9c78400ee9982d003799e8332f5eabc9d9d7479b001283cbe83f3ff6ef61632dae30e520a0a8010398018f3f1acd59e34a3923e72d3c7e00a328f9ec7,0x8484c5dda7a3bb4acad09d3080d04f376913c1018af3c415de9da8d771e5f50d775e8d02969fed086e399c806eacc17e81a276fc23ddcb2a8eedfffce37f8944,0x46df9a8007b9da84f75c212d8d97edd110859cd63248cc916ca01a60ce70871061757c8f3d89a2881c59983af9305c107e86700afed0f4937513d7f61407774d,0x886057f3c0127cfe5e6b0242bf0d104971353fd5b292002bcda749a109e80127312896251c851209935d35d35c01038ddbff9f0be00d313f57c1a703ae925bdf,0x13fced051da7886636ea6acf1a381d0a2418966b9ff3ce400ff660c120c6bbd1a5bb3c54a576dc41cad7097f9d27c04cf1b6b80a23305af07e3ffd3fc29ff68,0x1533ec8ff59bd29c1e58e41244051699aef21db76fb41e5fd66a32d9cc79e25baff85e]], by decide +kernel⟩
private theorem c40 : okE ⟨8,0,true,0⟩ [initEqs ⟨8,0,true,0⟩] := ⟨2, [[0x8312b4000118d509e01c000318bfb4278070000c61bb6802cf3b7eefba8df61bfcbc89a795e400e0183977e7802c93fb12760c07000627968bf54012c1800003,0x26aa2fef7fb2c2ab72e14a0062cf1fb400014fed1060ba8838003]], by decide +kernel⟩
private theorem c41 : okE ⟨8,0,true,1⟩ [initEqs ⟨8,0,true,1⟩] := ⟨2, [[0x5cd174b2c00379ebc0912d0819e7800713174b15cdafe7da001c4c004c9e3617a0fb6d7bdb45fc0027cc1c004c9f41addbc28838005e3cb443400234d1000773,0xc005fecd1cb4dde8135ff1c00409a5f8954001b0c6becd1d6182ea20e001]], by decide +kernel⟩
private theorem c42 : okE ⟨8,0,true,2⟩ [initEqs ⟨8,0,true,2⟩] := ⟨2, [[0xac556b46db4206038008931785f420ae6d7f3c004498013030c8d917a7ddf76d7a54f2322fe0026c60e004c0f5fdc2fd6ede1441c006e1e5a540042cf58008f3,0x9090b85fb45e815377a04d75e400869a5f85100108635f668a5ebb3ca20e003b8f001a0010e7]], by decide +kernel⟩
private theorem c43 : okE ⟨8,0,true,3⟩ [initEqs ⟨8,0,true,3⟩] := ⟨2, [[0x180e0046cc5e6adbd082b9b5fcf0023662e00708c5c55741f7354bbbefe0d35b3c8c8bf800e1183976006d0fef5fdc2fd6ede1441c00ab1e5a20033e7e8010d3,0x60024197dd17a784dde8135ff1c00ce1b6b8010831afbd7e8475d9e5107002a862568010b38d8305e5091b6d08]], by decide +kernel⟩
private theorem c44 : okE ⟨8,1,false,0⟩ [initEqs ⟨8,1,false,0⟩] := ⟨16, [[0x7e953819d6ed83003480618eeb89d1da710593d6ce069deed9aae406900f1033c07f607650e438aa812358d91d4ff448f02d9472846a07658e71c0b4c1827d83,0xdc01f49866a6090979168a3e860bc16fce7824263fb03b2076f3c302c2f6f44211007ce7679178e83ed7275c658510d3c9f6e2dd86018fc78819e039c706fbf9,0x3cac2a644aa47247e7c92a018633b40e1f1b2e6912a8eb22ed175490c415ee45d94946034586182ffc07658f9e3de5bd8fb44d5bb6b1f553173800fbcdeba4ea,0x31bc9c0b04a0a06611042083a024eae9ec95d3aba7093f3783d817a03c6d833120a3127b57cab600e5b1887b7013026cb9a1169ff96ea2267f829821a55f94be,0xc764d61440164cfeebedb2da98106f8fd05c506f4fda062553ee51e20ae8d1e6f63ecb15e076a0ffd1a02604f2f71ff397b5df614c00de85ceb2ff29d7d23748,0x2557aaf7a6cc76c03898606c84a0988408820a8ec564aa1f56a1e6fb122eb543f1e67a53de4ae940caa1f005a8078a32364444255a190801680d144bc1a1d254,0x9827de346ff1a1a8d535665d307d19004a73f625955e32fdd6c727b31e92d8e979638e2205ef604b5019c931a6120ecd83dc800caa1dba06d323002529a55fd6,0x34183b8a47d3399848ccb5de14016f188723607159f1c556aad5e4803d39369c0f7e85f25bdbf816803efe4fd82560358a674d704006ce7e233ff8f4948801f0,0x7b2df803063dc751297daf937dcd613ebb7902d0478c5cfad5e4cfad59fed60501304841041500a02609082082a2c72471556aaf0346a7fe39cd802ec1f4bdbe,0x87c0059331c0cc1ce7cfaca2291185292497eeafb5ec95d185d95315ddafd89b29802d5262e924ba8016fd3956de79625505226725220266e624be523e85267d,0x801861d3922ebef646bed4cdad45d582df63b7a4ea4a2a2f0df53d815090230c8210c190df77a67d582eee3f402471e5841d83005a47e0bc14d8ff685e61c541,0xb83c6fc1bf7006bce2b8f784ac7bc5c1c01ff1e011b973e282313c2b2f2bbe35b53003263d600c20fd0df012b9448a90a566e865f45ca0df3f804fd3b7c03d46,0xa245284b8aa91b1d6d6cdb31cf601330edc2e9342aa65802de3f401901ebaf9c7b7efd0290b4829b3bc4006347e8610809e63fb9a5a69e399a4dd7a4d303e834,0xfe9300c01102477adaaaba06c81b36a816993b4f80e225b40e226846d654da1bec603a5e76c16e7829493c6aaf05392624ef6eeedaee85c00b50c3300355c100,0x6e2c1c17001db66f0052a26151052dab42b3e4e5fdc6907074de9be6e400d292e70a4f0186731d1d7af50ae26a82e003547e9a546ef8bb9e0e1d0c499725d52f,0x5f607e18c01a51a234515fd011d680b68000d8ba01fef6bf01c0c339e26cce4fbf42b3e0eb0eb13100116ae992e6e83638906213f818efb80c339db7e6f2ded4,0xc0619cf1b6dcedabda8ddb0b82e003f5196014a898edd395146fce35f9d7f38b9f802589b47e65d0bd8f6c37186f7f9bc6f718f46980c0c1da78ff96428e5c7f,0xeb88a0620ba20b9e9f814aa1feab4aa515fdb225f6ce36cf24db5b2f77b2e417030ce78c135d7f216007cb8aae2bf7c902daae9a6e9683649d39909fc9d2777d,0x8b3705fa619ed1f56e01164d04bf91c7873c003e13f5949021882fc8242f1dcf27a76ddf80d88a8149e00866784e741cf000f84e71cec184300ee0182d1830ef,0x8652daf73dc21005c277cd3c5292c092b061732602812e13055507ebec8bf3312ee86d525ddb402790d3abf911e5c9e94e44c04c682d9134404cdcc33d05c1c6,0x201876643e1f1f18233296894bfb1a69d71b2fa84835d0061a76b663d5a0b5d8d67eede44bd36d840c834400da4d15f0d423ddd3a91040246954bab7a5334b78,0xb3c43cd01f2e8ddf97dc57360a84809844182a2ff37de401482d4009ce601e2f224fa39e786deb8006c03f04749a4567d00b8676805c93c02328bf38c11b950f,0x2404c220c15034ac9edda58d6e0f7fc1e01880e551a128a89a1005d832ca039e0c17141fcbdeb35864e88a774c1e5c4435c51fea9175cb9d305d307d414299a2,0xc1d9f4d5354b4b4ce5b6b8ba669cc30e412234298ef44828c50204070c05de1bd965267c72e13011f2eb6eff6c03cd1fb5483a3566d3011483d62a8840000054,0x7771897afdbaf52ed1bc3203e18cb29b219ee36b5c5eb4ce72a5a6739502e1c301ccc7af1bb3c5f50aa94efbbcf2bef1c6a880485982d193c41f6cf4bfc2c187,0xc16a59d08179104c09a3be45da1b7211701a58600b40c5c13ed1fa324ca5ba51469bae278e02ac8cf6d97264d174bc8d2aff6b20b02b2f21bca02400f2d33e00,0x55eaf4fc1001d89b4f43034cb1fa185e46eb01386611ecfad6a63bd766f35801809ba953fc0b52cec7bfd88e500d4138830f839aa09f98c8fab338a32c3d05c7,0x28e5a0b838c28e7a0e0bc10e2f05e7adb5ae753aa5ccea755f58cae6800ba4c09919f8928bdac01741802d0360fb7f997a980c3e0fd2eff8302dd711d0d51d0d,0xff0037330a1565b7617bbf6cf2b776cae400d74c4a25511c2cb6c42154007986fd227a7e9d5fe6bba9801eefa9801721da00aa67ce96e90d4072d1802d639131,0xe009fa4fec04fb26a06cd1705b4d5ae44394c1f8c00d5704028914a12e2aa46c75b5b36cc73d8037c3b70ba4d0afd9600b60c016918a13a4b749b7e536772796,0x83207906a2eba1e34aedaa2302a2202408820c821811815110130441064016f933e7a6a1018038b84a0a08608820a80ddb5de113c8d53d7e304220440882088,0x25050430481104190daa29ffa8a737ae7a02da29c6e6751f8f495a8f032a86fe0b500fd82c07f8d612ad0e7c8aa636a17f1142304810443f8b06c1282811842,0x24aa03da0104dfd00ff6cdffd816fb3c4d99c99b4ae2adc9d1d7ab91cdf6fe0a0ccdfadb378029ca3f1d29a1773d5382a3f6ba39762241879e1282821822082a,0xd30c802529e0426af957d6c7abd6bcde3fa84303647eeec564a8c97f4649bfa53ded464e3ccd89174956240caa1bd82d403b4650bef38255a1b2f805a032c2a0,0xc8430872c088f981155344185ef6fc94c2a05d0bbd46004a73f0a2a36f97629a883b30812f929796cce284ffbf1933f7019c931abee4ded3f407240caa1e3a06,0xed1d8ab8501002631a81ff83d496f1aac5e5d2722eec152dbbf4021d9914586bd5a5e00b5e76f370032dc9569dd15342e5c9742911c00baa689651ab2ec04494,0x2a8427005e04600b44f1048f822346d4023053232007ca6f322b3c43cd4f9197b7de12854d03d2a5d22147002ea1f85a46aca5811253b4088f9ce3e0383c5c3b,0xe80f401ec99ba857e7401684f1b7f520ab2eb099aafdf1efed950fd8043b317223418fca8200b64c48d6bd702936e684404e20b6d76da851aa1768e9f00f066a,0x146f18aafb6738b1a4724ec2adbbe8e9758f41b79950e6d8007b6678ff397803d21da0453cf825c6d4a07214af424585317e803c13894536a9c8c95d2ddfd22,0xd784ea5adc1c187c1e1a9aa9bfa03738070b3b429af127a2cc00b526d27dd588c4673f3e49695]], by decide +kernel⟩
private theorem c45 : okE ⟨8,1,true,0⟩ [initEqs ⟨8,1,true,0⟩] := ⟨3, [[0xea800d50ed016f478fbfd05413f83a95a4c14913ba6e802ea3a09ffc002e93c7e04a2e429ca831da4694bc13c9ba00bb0dffa4fff6a2003183f404471802d03,0x61a9ff5862a2880308345d2005a478fe3fadfe82a09ff866820dfc03805a63e08b87dcf893fc6c4401729eb5c6b7fcbe309829719ad4898893c9801739bff888,0x9d040e00b58f840945c11063f86efe0fda54a5711526816fc016b1bff9ff6011d8e36005c475ff7adfdd7f130f498296b224c44eb8016d18b9ffed002d53e135,0xfe037e19a0bcf006087c1170070ddfc2897afa003203f682b54bb4fa295b82f947802ec37fc6dffa07400c60ed005a4725fe3ba4d02fc54817912180a8980171,0x57892a7844a56ea1529a26ed200ba4f0d0ad71f6feb82ec02561a23f5bfbd863f83930aa7b32f6b758b005ae74103802eb34c226a0dd00770695504f]], by decide +kernel⟩
private theorem c46 : okE ⟨8,2,false,0⟩ [initEqs ⟨8,2,false,0⟩] := ⟨14, [[0x827f97395797a81b00fd58d82b206b78ddd4d608396db2dc32bea052b02fb95c0ea138daca1b81abb3126106fbc7befd3b482e0a340ed056746882d13184f3e3,0x8f0822be4db531ef329d7997650340d821860919e3b88e8cb2fcf2c65fb20ced0dd707e0275e91e3948105a1304a0a02611082183a097d7e0347f1a01564d1b6,0xf0be6c7561e6850bf9879601ef669c2eba5dfea620b6a0375a61919e6cfebef06d879ac270171c7d80542d16008a673df9c21646b5484e81f0207e0c604e06b7,0x40314dfc77271ebfb67d7ed9bf95804643ed70195fa471a4438e15bff2649324840204244c09c49ddd005980214039dd8d69f8a607b3201178ed00996642aacf,0x997ba813ba8125bfa58e005fc05139ca95a8905f00b16e6c6f01a20b9b934ec0416a183d08321e690b610e15b1c2648661324e805fed1daada80fd5980598021,0xee56d72d72a44ecbcf583119b94c007600c60efe56fe7c7f070a92c6cbe17658c6bbb5af997ba812f28125bfa58e006ac0eeb9ca95a8905f00b13e738ed3b5af,0x9cd4db9a14376219084fbc3af6095701182e8dd691e6c87c083b1ac525826bc2f83072f8058d03f7b215f64dee3a6dde993885714e2d6dfc06129aa63f86d5b6,0x8064234cb36a3544fd82aa84fff312f0001a35af609aaaa15de4c6055299cbd4caf1f500a566957b7d416e5c8077331460ca55050b06ee412d008e83556c6580,0xbe33efadecc010afb442740fbd03c3630d600e5c6c27354679a425f2c49fa42abbbdfb7a4c3e9d7d2f7f19d6008e062594d6fd8a40362e5d008b07e806923007,0xceb0a637194802ee3ab3cc6600857da213a07de81443186b0045e31200bf8056f66ad7bef8375b5007fd312be613805ab1d4184925b14953b8ceb0a637194805,0x729d25e578b4dd9012ea6ed84f75422b3fb834dd5baa130cf2d70086e7a07d430ac1fa017f0093966ad7bef8375b50052d312be613805ab1d4184925b14953b8,0x3a94b9c09152945587e315d7ae3355e91bae40bc4fc03491896535b7fa188b5d600e606c100a5a75ef41ed3e4b9666d5fb92e7d42b781fa429f70b7f35272c7c,0xb28b82ba8345faae803572eba66abe6d560e0feb0f00e68e62929e34f2365e5548ffda5502f401e11fb700d310b88b7939070810e7192ca2e0fd60c14e99ebdf,0xb4c3f757f00423560041905761345faae803572eba66abe6d560e0aff0f00e68e653b68cbaeaba2baae05fda5548e00ba8fd6efd34c42e22de4e41c166b9c64,0xe354bfc1d3d85699c010a8c4bf957f794b2ce41c1fac1fa0f614fd6c7ad8b79af7208966dead66d8700b52321b4790adeb4f6b42fcd5204571c721ca7c022d18,0xdd73ed83caa0788c6d583810d53b4790fdd5c3a25eca8fbaf35879bb8019b0642043b0ec224fb2c845f2442c6854a937a180b3c5f9abdd5ff70ebc9f28f3f947,0x1a35af609aaaa152a4c6044a994bfccc9b6c02969f8929860988ee201dccb4648c954142f1bb808b2023a8d55b19602736d2f050de7864213d10d09d408bb27b,0xfe44adb44cfb7b9a65eee8251101308410544c802999b661ad6a56da3a1c0a998800c24f00611a77a105a00e14600ba0c8469966d46a89fb055509f0e625e301,0x10025cf81ff6ad7dea7c76a4ef384e05a74e7c09dd40ade4907081205dd0e7f1aabc142d1b4544f9841b4b98f6cc3acb98b7b4d4d01e2e7e22602d15e09e7e6,0x7a25c82e02884c228280984420860e8b47d7df02ee66198b3b876ae619dcc7f5af051ac7925a008bc757380a5339721c02a451bedce0294ce5c8700a9166167f,0x5ffe5362cc175a02914fc7fb4f54074c10a8fe625e2e0477f5577e3c95b0c4ae9b60402421894660379723a8c27c89af27d3423a61904f4130480982420860c8,0xdf827a59e36d06bbba7c889be3755e747ebc148109845050230415040e57d74e00fa0c8227513d57927ef4fc00f4cd8289f95735007c478836a871bff4beffa1,0xa0806984142b070a7c77bf7c950043e9a29f355c05647e5e3bdfbd7e010fa66a021dcd907000220a7f63f850a5bb99127e6e9df827a51ba6050a5bb99127e6e9,0x4d057c05b59895b1319dd5ee721e2f48438805df31ae1a7b8967802ee9f00c180d3e4a2d3e38d3edd58ed6b8f405219c176c4aa5fedafd71eb76b9037009a530,0xe80ffd6815d31c67fc2fe6f8070e71ca9a810f0096479e2569271a916f01abb3126994cdec4c494c2210828d03f4159d182868344eb71ddecf00b653c36fda7f,0xaccb2e57a0656ea0fba4885e2035d4c49de3368e6c14dd2d250be60260d43408c4218450743893601c6005a94f10dfff0541410c420845064058cc580301b005,0xf408494c49de323839b043a325a4a17cc04c2a86811884308a0e87126c023856802f53c7a221c1510c420845054058cc5803015aa00fc0ffd68146b19affbdaf,0x599af0a2406ef928835ffdac3cf05f57ed20fdfb4f044ea8025bce412e277711b6e235837f2921a99f880f7331815e181b0fded7d665972b452b7507dd2442d,0xff3ff9221035c06014acf58e6d4cb33a5e965a96b8ce16a4e06e06f4ae2e375dff499d690006fa3126994ecee922fe525057507ea0a754d87f397fe35ebf67fb,0x9946fd35926499c81b223c02f86826110330c86114191eb55c04d7710179fe0b04821884282a146fcf700b639fba05dc1508c421045054051cc59183eb406fc4,0x2a22066190c2283a0f63d804d7710179fe0b04a12086210a0c851bf3dc0062e7ea664a0542408c421045064051cc59183eda010827f989922100e6068bf56fd,0x489f1a6db0dc0ce88f25a5f6e488c3bbe1c2f6ce387467bfc303a0a348c19ce1bbe4be705c944c05a7b040a47e68bf56fd9946fd35adb24ce403b91e017c3413,0x443115c931a13e1cff31b7ce21ffc6f25f3bd7ecbf672faaf64bba2ef4e777ee02f0340d211891573559694d494d5a035c07e818dd3af9faf9fff63170bbf5d3,0x94885e204e34c6005a3231186362b00e1c7118c7afb5860a23050d6738efb17a11f21d1b402e49c874bb1b83eb2992afe83a333ffb4c459ac02238c4bfc6bff2,0x82fabf6907efda7822754012ee6302bc2d661db925ac9456f6ceaf20f75025e50231214a442df409cf4c6005aaa335fb724b5928aded9d5e41eea04eea046242,0x12275faba46a093ff6785779361fce5ff8d7afd9feccd785030377c9441affed61e7]], by decide +kernel⟩
private theorem c47 : okE ⟨8,2,true,0⟩ [initEqs ⟨8,2,true,0⟩] := ⟨4, [[0xff45979005f862e7f4b801769bde02b847fd47fbd6f9c55cc00754975681c02269cf8e5005d47231ec8c7ac2223dd5e492f47e35915615a00c68c02e89802e83,0x60275e086ba27a0aac284c120661104218320160d424088210c191c65a78aa252bee00bacfbe9c8b802ec3e00823ff6ffaeadd5b5293052f6a5c3fa2d95c693,0x6086f68b83d86e8fda8f8eade4ed5dd5fbf533d67ec02629d049f774abb51f92f34ebab7400c80c01751c8c409043d61111eeaf25b44f695b0aef17e8031830,0xd3aeadd003083005d47605c1017042461ed1f07a2707f1d9ee932005d66084ff0d6c11cc00b846086bee94155f80dc1e82005d87c848febee94155f80dc1e820,0xc3af9ae04204eb7b688f857ff672d5a25c7dce50063870251f9cb44efb69752eeb297b52e1fd37e56d518f4df3c802fe3170eb802ed3a091fb7ba55c447e61fc,0x135c88f041dd4f61689e7d14c9fc0a72802ed3c36265b3bb5a3e15ce59ca9df079ca01010c6a89fd6b7adfd7139401981f017775002e]], by decide +kernel⟩
private theorem c48 : okE ⟨8,3,false,0⟩ [initEqs ⟨8,3,false,0⟩] := ⟨15, [[0xb9cef9601f44d40750e41cf2c093e37a7733be1a1e0de67c5880d223e417809b1daeee0d9eb8abbb43d3d94921dae6206334fd739df2c03dc9e480e8c180e8e3,0xa130882182410860c802d5077fd273882f97f816a438720e796049f1bd3b99df0d0f06f33e2c405291f20bc04d8ed77706cf5c55dda1e9eca490ed731031a67e,0xbde8f6917acd26090401e90fd4cfd8041322c01e8f46a058386d1b33d5e9fabb0a02655d1aee7d7802081c80d237303aad60eda3882610c1208430546bd7bde2,0x96d0e0d294e1b9070083130121c83be03f70457798aeef51d7fcb490e5b438348d3f78c7aa701f8220ff5bccd785816171dc001b7e61204621022082a01e491a,0x20860e8e4fba8039a9e5bdf823c9d02bf00f29d09034846303845c863efc111f8d117a438718f54e03f0441feb799af3f8295e38722bbcc5777a8cb56c7b5243,0xda05a006063c9009683af609a4c1758684a120860904208320d29520d340ec0e535609ae593a89fb0654859483f479aeadc1621590d84364fdf84c2286811824,0x304a12026110c238420170542408c220843074372dd3b7375fdb74e01828d5e65720d83bcae18fc4026a1df8999d2a5807fc70b2c1dabc5796ae9090187c7eb9,0xbcb574848096e3f5ced02d003061a80ebe51730c10919c460546414c1208470841ebfba7b50f84e128480984410860e805c360546408c6208470843ba7ea04e2,0x8e108774faa8271182509013088611c2100b82a1204611042183a3db74edcdd7f6dd380610357995c8360ef2b863f10099c77e26674beb8803fe385960ed5e2,0xf7bc542609043048210c19000be0effa4e7105ee45802f43f945a4982123388c0a8c829824108e1083d7f74f6a1f09c2509013088210c1d00b86c0a8c8118c41,0xce8bf4780b163f54cfd86a1322c01e8f4ae0a530da7abcd216e56daecdeeabb7636ab6fe8d2609ad3802049c80d237303aad60eda3882609043048210c190096,0x1609023084304407a7ed605c2505022084306402e128482182410860e8e34450502308430540f804041fbccdde01ef210094c607c040b1e48039a1e59046d5ad,0xe2d50e6dac65f1eb06c118420822058a1fb84e0b02a0a046110421842367144868bde1382c0a848118441086108b743c01f61e383872a92cd06ac814406e686c,0x392ddba60dc761d42418c4208470845a1b86c1204610860c86ee8dcb13c4064983048118421822037190230c8611c19004c9fd7806ad3bef863d9b73cba00f08,0xa0a0460904218420170982509023048210c21048851140dd49a9f693d05e20ae30ebd5ea6e2e2f67143d0ecc35e37e00f630c1471182c1a8681188410860e8df,0x8322651e4797e5d9e3d3ee147a7d9c4709825090320843074621304a12022182a00bbc9fb9d7ec7d4924ef41384c12848098241086108664bbf5993c682e1304,0xd006246f2c00dc07ac1b69319508f77ff693b89ce627398ace27ff724f3f9273fb803701c381e029e09dc5b973b8c04370581505043084307402c0a828218421,0xeef98dd871bd5ea0e8c71af8ae8c04e1304a120660904208423d11c26094240cc12084108416b45808c0361c3e07d25f2c493eb7a63ea08c00bb0dfb998c7c26,0xc260942408c210c1d048859140dd49da4ef3bf9f1057186a9f2b41b061ba3503f960b0280988410860c8ecb3a7f43a9d31d2bb62ab5c094052e99617075f2e73,0xd380245454f4fb388e1304a1206410860e8ff09825090110c15005de4fdce8b8bca498f9542709825090130c8210c210cc853d73c682e1304a0a04610860e805,0x802141deee8825008402589a234a9b0e9ccb80a72b4f573d1e48abbccc4cada014f0e1c1b82c0a8282188410861080581505043108210c1d096c6ec6e7e5d9d3,0xcce57f9403969da83803dc9c454021d1eb7a348040582509013088210c1d0f55ecc9eccce2131c4fe0971eb6024f0dd5aee74fbdd36912fd3690fbc1258bf936,0x63e117255beb98b0d88bebba92b687f5251692caff28045d3b507004e9374257f7d56e9dac64324aef30128b01b363e117255beb98b0d88bebba92b687f52517,0x2bdddc4cf7fcafe9832934e007d0797620b2560406641182509043088511c1d0e2e5d4e007887a05ee2c7cf64368087e3457f7d56e9dac64324aef3012d58186,0xaeee640ca2fb517e359e2fa82d09034ca6357de0b180c6f4c14299d87b4f9a1a5ad2b9a4c100a8c75e397d583eb964eafdcc14f828541bb53cc3ac7e4fede4ff,0xa4fc682e130460904218320170984511013048210c211c201b333de7105ec6ac82bec3b0352b557d5bf31f95fbebbe7b07a1c60a1b0fd5910702b085ef5ccb7f,0x4811842183a2a5a6eabd9eabfaf0d8e042709845090130c8210c210304e1308a1202608860e802fe27ed8b9abf89b880270984504c1208430747a468651579f4,0x217964385c1a469fa42f72b4f941e09e7629ec429fd8b79ab4dac98f4a6dee9eca7db997d0319a60a578c107b21ef215913e05c160d42408c210c1d00b82c1a8,0x9705c2604c22084306402e1308a220260904218421a50375662ee32b9555a058086422e0a6f8d646414dbdeb996ffa1959afdd381a94218fa68b4240d6e9db0e,0x860e8a95983f2ece8ade84924a2ece1384c22848198241086108182709845090120443074017f13b4977752666e0209c2611413048210c1d1e91a19459e7de34,0x30646d5c40d371ba33c160d41410c1208430747f4b3f6b979d3ace7a79941609043048110c19006528eff2c73164b4170583509022084307402e0b06a1204410,0x8c12084106452ff8ad2ec15731df8f4be653d9512ae65f40c69982964334100609c069729ba7a50acc8f976e5eb7a0593130f40b294128a52705c1511023048,0x2809824108610800882690019d1b76999bce5807fc739b6deaf15e63d6e1202f18edbdcf1ffc019b18481188408820a8c900f0c39ae177b3493ed7a97d609444,0xfbcb06b609866cadbffedef704fc13f0d85508c22104506402c21884108a0a80d81509023088210c1d14e8afb84d27d11c1509023048210c1d1cb6ce2388c128,0xf6c50ca863c035a9fbe2403e89d35edd804a6e685022c1f500a5c79d404374ae4359ffdd08160d41410c22084307424f405291dc0e6bbebc06ffc018f1815fa9,0x53701827f3c48d86747bb9d53fbc1b3796f4837c287987eef17fd031a660a590fc45df4ac64ceeb4655b0157e3781b3c3b17f5f38ae5ac3622faeefef8d3defe,0x80984410860e800c146af10120ddbd01fe5b4026a1b76999bce5807fc739b6deaf15e63d6e12030f8edbdcf1ffc030318481188408820a8c900e943f404c9535,0xf84e128281184410860e805c360542418c6208470843ba7574271182505023088611c2100b82a1204611042183a1b80b84a1202611042183a1b9bafe82e1284,0x2b40f35f3a8086ec059403fee841b02a0a08611042183a127a01e18dddd0d8534026a1caeff29c50919c460545418c12084708419784e0a8281184410860e8b5,0x9dd4daf0691a7e22efa56326775a32ad80abf778186c3b17f5f38ae5ac3622faeefef8d3defef6dfbe5431e00f94fdf1201404ed8b4fbb326440686b23ebd720,0x20032230b3f25fe8b22fea567b72b5b59f6c3a1202f30c2b6816800c78c46c011e47e80992dc05ff4dcfeb17eff1bcc987867784ebff2f64df09035ba7ed34d7,0x705c1509013088210c1d00b82a1202611042183a0170d85509022104507406e0b0882104228321dd3f506a78f93d15f96d9c671182505013048210c21001104e,0x6a78f93d15f96f4471182505013048210c21000f24e20032830b3f25e968bfa959edcad6d67db0e84808fc30ada05a003243698836fde139a3fba5a62dba9e2f,0xa317b7ef09cd1fdd2c92b6ea78bdc370542404c22084307402a120261104218320170d85509022104507406e0b0882104228320370d81509023088210c211aa8,0xef4bbd1e0011a878040c800dda9e6cadb236625d71fc9d0ac943f24aff27a803db3579438906916d04c2284821844288e0e8b6406d006047701ee225c436805c,0x8028099e13bc390764b9cc4761d63136f0287984950f5c20055ec6f36ab4e2760832bcca6c40202e1dc00151e792050d873fde973434b5904690f005521d7bd0,0x98256098928097dfa7de06eef74af9d02f3c6d3a46eee41880ce90d15f3ba57b1aad389d820caf329b883d8c3873e8766e524f0287984950f5c200504c70dc83,0x197fe6eb2bd6fdf95fa8294c361fcdf4561af527424fffad7850a837702c05f5fc0df3a4fdf84c228281182420860e8e4e7401f3]], by decide +kernel⟩
private theorem c49 : okE ⟨8,3,true,0⟩ [initEqs ⟨8,3,true,0⟩] := ⟨2, [[0x118]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c50 : okE ⟨8,4,true,0⟩ [initEqs ⟨8,4,true,0⟩] := ⟨6, [[0x2f8114291204711813048107400408302d158dc0a02508c1208430640502304a1182410860e845637146c0066e62db036bfdfb770b62d8055a3f4018d9802ea3,0xc2653a048521408e0a04408860e8b7c10322b820645c58102a2b06f48301b8481184218320180902308430540c148501202410860c80a42811824048210c1d00,0x8058840cc1218470844927440f5310919aa4d0ce128006806b72dd941a22b02808c120843054050228460904218320055822e201080c5d6d7d4ddf0d36a00c7c,0x8860e86d4e1bfb8496a0870587490d6264670940522408e0a04609060e81242805843048611c1d0dc5246821c2621033348a13c250148480982420860c81245,0x84420860c80a013088410c151d740958a28033c331b001871e5701005d8683974a77a70bfdc6fd1b346cd41dbc00ca0f5a6f186f8da8031e3a70502388c09844,0x4811c4605013041d001200c2811c461141304810740043a316f6e409509c461144404811041d001220e7ded2e3ee2df326fee6d6d20a013088410c1501408c09,0xe148502384609022183a1010222f820c45704188a317a7b2f600dc24088210c15138afa148500984410860c80a42811813088210c1d0148901384c09820c80a4,0x4c1208430740901388c228260904218422fee0a0271182504c12041d001260ed101fda21384c2284809022083a0025218ee56f0a874f9f6f0fe31be50bfaf4f7,0x2d40ee13308299e490b61280a02404c1210430644020145224a831c16311130c8e14c2501408e130a621042383a001811dfdc1404e2304a09820c8f44809c460,0x3ed109c261144404811041d0015e8e1c00c08d7437dbd7661d31dd04e1184408860a8c5410322f522c3d5161404811824182a209ca1c70988454e32686709409,0x848a8320b8281184420860e81e41815c160d083088611c2501404e3306811042183a0018a1c12a1404e1308a09020c882542811c46094120441074004203a706,0xe03cbf6d7a7b797f1be50456412a1404e2304a09020c81242809c161101204430840521384809844183202805c261106208470741724c32e0b06861a4470a612,0xe9c3bf9f0a01510c120843064612a1408e0a88631022383a0dfb7b22a708502388c32866110221842001871d49d81b5425653f16ed31b0017d1fb1eab6874d,0x1280a01404c2210430640b22402c1a026410c23842029120471983404c210c21000c50ec6cbf39977d9c2704c22084305404e228261104218320e1f4027c9fe6,0x1b59eeff7c5b81f8b62404e2304609022183a1158de9f6f0520b0881182218320490a0470901304830740522402c22026308e0e86e0d2c410e0b0688998470a6,0x9082182a02711823048410c1901384609082182a12102a29aa005f67de9c01a01c27de591582da3668d9a83b7801911bc04d8e3ef9b3803243006047aad49d8,0xede120671186508c120c430840032230a2dc2401761f83b8770b077edeab007857b50ff5df79bbd0061876c24a2a00bd8dee7c0f9dcda3ff7412a8ace9e13846,0x9830a0471184504c12041d0010f0ed14f500fc2711845110120441074004a035d001989d8f7e605c1504c2210430640e8900b82a31824208e0e8168254077a22,0x88ae0831171e040c8b4081915803708c22084305477880180a2852140281104218320290a0460502208430740522404e130280832029120471181404c1074004,0xd22b68500b82611082183202809c26114130419000ce8cc6c0061a63bde6fbc2a1f01e5fc3f6d7a7504068b7ee081516fc290a0470901204430742020845f041,0xa9a3454c8268670940034030f55f9ccbba4542809c13088210c1901404e2282611042183a2feef402101da2023c0ddc9f7b0aa9f216eac1c2805c2308830541b,0xb18e4c8ce1280a42811c2404c120c1d0248300b088098c2383a1b8a49504384c1a1a641142784a0290a01404c2210430740920c02c1a026410c23842249ca207,0x271184504c2204430846de0a0271182504c11041d001564e122dc255007a79b4005ec761ec2e2b3f585b848b61404e2304609022183a31f9b6f0924c10e0b488,0x421842122a140280984420860c816437058140cc8218470840d24418e0b2281998470a61287b006087b782809c460941104190ff70901388c0984408860e8120,0x4306b4b671b0260942308830545b8ac007846a5f4eb47960088e7eececdc6aad1a75a3e367b1be50b671b2d869220c7058240cc7238530940522408e13028198,0x10c1d01404e2308a098440886108dbc1404e2304a09822083a0024018b604a8b67dc04e31db101509022084305404c0a846090821832026c0982508c12104306,0x40ee130a879b0490b61280a42805013088410c1d1e9125418e0b2281998470a61280a0470985410c211c1d000c10f6f0501388c1282208322d0a027118130881,0x9f2703f01d386ba43801761c246ac7657b2b375a3f9968850138460904218323d5040a8a50b6164db05214048098441832209ca1c7099548cc826867094092d,0xc410e0b2281998470a61280a01404c2210430640b22402c0a066410c2384202912047198140cc210c21000c50dc6c5c85069b3f8d81388a1182410860c8e5bd0,0x7d368d3b96007947b87a767f026aad1fccb444809c4604c2204430743fdcde9f6f0520b0482182218320490a0470502304830740522402c0a086308e0e86e0d2,0x11c461141204410740043a316f6e45b09c461142404811041d0024d8ed89ee4c0a01709463088411c1d16c2c9b6807a26cdbc3414e430ca29824188e108007b4,0x8be081915c10322da5e9ecbe4e0dc24088210c15138afa148501202610860c80a4281182404c210c1d0148901384c09820c80a44811c4604c12041d001200c28,0x1ec2477d43e9288aec41d43fec6f942d9c10322db0521408e0a04608860e840408]], by decide +kernel⟩
private theorem c51 : okE ⟨9,0,false,0⟩ (q0.take 1) := ⟨11, [[0xd8b7abd7893800630cf2552003c8fe87b54b76ec30b9508010839f7f5c9fff9afbfc5fc47b34a3a9c003187adf85658a82c00781e00a227618f2c4ec01800783,0xfc368f2fc514006bc624a4b7dbce1491205daa641b8062ffc2416bfabe330429fc0102be35bb8ee163f584c1204609042183202b88b298c403c630630025e0f0,0x229544aa2dea3f881f18503e7e629b19d1139fe996c378800f03b42821144a008a4c7c06cdd1dd2c0b4c55cd76b982abe26ad8d70b92e405fc0219725cbd7df5,0x27604ffb0ce8506b91756ee9a3b3ff85c798c587ae39edfe3807fda17514dd7654147eae0cb5ff8149adb8d551003dc64454a91b87b7e32c2c24f89d7930c27c,0xb9cedb001e07047abdd1eabd512177a4ecb9109e5e3fce0a8880984410820c81a7630079435db90e6ce6d52728e00d20ff8d3d0d51beea54401379a274194774,0x391d4c11a0fa58c351d3ed207e00259c1fb8091b2e6b57445108c2efabcbc6ab8eb797a0fddca14eb030168c767dcfb5e58b437ab1af8001e8e71ebce889cf1d,0xb069a1bb65dc9f0934f1c68716cb885ba43c0089a686ed1e8a7da78e1d2bbf885ba43acc0010c7e2fba37ef107063d174c0b8a3ed067f38f848889fb00c3a62f,0x90c1cdbfffa73e3fe04bc2c069d12292dc34201a58957b07d80939062a97cab0b7c3e8ef947050c62b9bd94de57009d834dde8ac048ea6e1740bde81c0049443,0x666f8c74c7cdbd112b1247d3bd112bea012a4df8e700110775c97b5c45a7ee7d86fd239a3bdb36d11ff368007c34dde8ac048410af9f1b896ea124f8c02d11d3,0xc57ffdd873f6bf3eb0839103776a4e3778ad6966c98d634069d18871caa6581bfc58991bbe6b84520300c3068b1b0065d8f0c361f9fa7a7e14c2f64470767bfc,0x37caf5e20a313d1ca5149acd6bf53fcc40d6218ce920a69d10a7fc61cd9f6844a0369ff8f476bff43b4ac3256192b0d12776e092cc0a5222202003bc79604ebc,0x63a39981c713dc46a9801e49cfc6401e9ce2434fcf28ebf9b4ec4b18afffbb0e7c087777b17b3ecff0431592c61ca5fd9d119579959e3fcb09cf60228d189416,0xde70b5fd820e5c6a7053f8ce09e189e90f1511ecb15f85bb6efd01c306219a0f9e000f2779cee191912679cf342229a7445123e8eb5f3adc952bffc530ff7d93,0x74738acdbb45ba68519e6a400841805a139f235ff61afd8e78ce78dc23adb26903d04e200420ebd14e6b39c0a161e26835ff6b8b4265c34902b053c702a906d2,0x6b5b989fe4e1ffbe2582e409cfb0c563015b0f172ecab900ebb33586a6ca11468d1bc1fa1b6d6a3b6b5b989febf8b8000451a3e78003c9eb0cf42396e04cc49c,0x800f03213859b391060d7f9e17c4d02e913656ca11470f859a6086893910c49189ad57ff9380a2be28a5b62b94f85552aa28012f8db2844a1369c1fa1b6d6a3b,0x3c9038ea2a8319c8de8bc852477a55f7ffe5500b7c9f27ea0310f6e39e7dfe46be7c57ec3f858c4c6bb261aa623db80218395f31339ff9bb400f41e016021ff1,0x214a6b6a758c0f1cfbd088878d292910a594a7c3f00a5a0003e0d1ba994982cb9299c94d879489f294e5fc3f03b252d00020866a6d4aaee46095735e780a7618,0x2214cd95f084d352a29ca4dfc689512fff696d2034dce5001a818b53816851e935a8a4fce306cad9422931b4f07ac7b1aa992f192f9c5241a24e3d7852f83c47,0x26d3c84438e4848a35737c7a4afbf53937b0003c4c8715f0b95a8ebb83f8565ca62b09424084304465e23d93bdf8fd801eb9c3690f1fa36e93f3f91c708a4c60,0xeb002446005a0c4b1b0b3e97fd257c9874b5d423b29269f5356c7abd6d1d11eda3a239402fd470df23dfb52b2e35642e9f2fe1b2f45d394b1e810e931b9e001e,0xdecb9a2d10013e3003f0797d2d76e0f119ccafc4c92d2de89925a5bc005f8c6a887dae22d1460b69e8d81c4672d851f64b922394f80fc1401521989f9e375a1a,0x8f8ae47dbd100a0171937e86f9dfa14fd3f53e03840d460b0af8ffd7bf3a4359bff358013a3003d0603e84cb74413a88ea20b8675105c4c0c0f942c58d45db45,0xcdff5b5966e5527d93332a93e55008ea62e198400f01e3a9ffb75aa11867c8838cda9a547d9e30b945c964fdbd210a50700a911c47e9fa1b35cbc008d8e5536a,0x1d21790f4e5d9fa7ebdf9c9e0cc2d0b42168f9b]], by decide +kernel⟩
private theorem c52 : okE ⟨9,0,false,0⟩ (q1.take 1) := ⟨12, [[0xf7e3cc7c2043c81c1284619042082a3ec06189cff07e7f5a5a4e573e1503e15ccc311de9fad37855aa070bac4628f9c82c001818934f13b047c2c4ec01800183,0x182420820c85c9725cb1bf2804fae5008a0f2fca0a00660688f7e137c2b495c8891125d889a3b1eae8f1241cb96a8de92a3c7ad538ec000c0e7f5fa9e4aa4f8f,0x14b280d4aa8c14a78f7952850bd9e2e11040de822822da6e3fc217b3475e98e6f6044ae4f22cfc1744bd7001266fce086e6e99d66ba981efe14340d91e128281,0x391f00a23b76047e037141400cccc4acd14b8454d4ed83809783f1f78ad55ff66b14007bcbe1c91f1449b02b1522a4d8e99d3658d7e5266ccd900001b1f247de,0x34984a0a0461104218322fedf8a7f50542408c12084306406f533c7d13ecc70dd8e1bbaf83d1b0a1b83fa67615c00694df862f1829ccde200128dd9ffd7aaabf,0x20860e80b624275bbc84c0a8481184418321802cb504c128281184418860e8bf24b6ee60a0387a24a05522cb6e547955e110941408c210c15133666ad45f8400,0xb5f400ad97f0dc734fa7170de5d094128281184410860c86d72e02a1204611022183205290093037b4fad0dc15110230c821141912bbd63eb6384c0a84809844,0x8dfa01b7b7e0c0018ccf62d77fa375e7ca36528de27ca36528dbb45df968027530d7cb4c8c59514dedfc37d42c2154f488a276148c536426148854535390cd9f,0x2e17c6632c31d42b0ca94da54ff0072e3154c388904cfec7c2c8d8e51da5bb4b2d88189e3fb3ec03a318d0670b02790738f8f8e4d6c2955785704a367ca3746e,0x31ba2b27e333471de953366499ba05a000c0d6bed0f8a4fdf9e19f0a7efec5c7d83051c63222e13b18cbc1515b9cf8fe3f812323970205244b1a81e200240dd9,0x9e2e4a51ca171d5f8d45c4f0eaff377589a5731ce96b0cd6ae7869ad30a2639bcc6027ed32483f657299f09bae3163e0b16dae1a178ce7e08bd5d3813339e36c,0xb79dbbb0e7c7e7c07ed83000607f85635e17936f0a3c3f9cf14be72c548db4412d104e214c58f58af867fb4fa50a69f185eea63a07866673bee01740db2bdfdf,0x522203c80f4162f13c140942204430445a8d055427e9ce302732c000c9a29f827820abd1a5b989e8bb697f24f7e6bbeddf7af4ab2b553f54fe405a28002a0c1b,0xeb650003271b6b1547e8915a0df5ac43fa81b2eff0a429027c071d6cf73dfb9b421aef61b1df113fb4e7cbe0383159f8624a16b803933b4000c9ebb42bc74079,0xf00d73cf32d4d2bc6ff53481e1e0f04f206c246407ff9735a416a95f19edb2bddbc52cd5ac529bf943789be5e6114b60f4e8c600184673a83a429eaeb9d659f9,0x54afd2a4bf2949720fe545e2bc7286ad6be8022831800611af8353fcdb63203ffcb9ad20b54af971ec0348b24b326faf9f02b2ed2d98d72d83d4c31800611fed,0xa3bec2d9b64e800a3cc32401ea583da5e70aa3d1eb5adae02e4f0792c36d7e2e3dd85f801e6985a3ad7249c352ae6a00600ebc30061fde0f2fc80fff2e3ae88b,0x641284810860883f2ca2c25090420443054496d007246625a2201a4c61e0c0d7c10ea3ff12ffea6049ce73bf44542e7cfdb713a36841be6b388db63e5655c839,0x79a119fc3620561bbe601b9801035ed8a36ad9d5b146d14b628da2800300e20569c0ac73813cc351696e3b639f1fe1905fce5c0df89d1b42affe1899cb21736d,0x24e563df3262c62726f6050cfb65e93fc29009e43c0a359a44eae8a34724246949582c482ec8a2d785693bc0477804bc18887a3ff10f6f88f000946000c0d5ee,0x6087887f63d686208bb259b50a2455480a000cd3684371cdb83aee603f1eac9d56e6251745dc500e77a5630009667cf7de0acda4f9d9b5af9c16cf113b875ae4,0x130ddd401f64fc1056a71f2e14b2e04828fe8c6c30232357d3f6a14bf6c7d1f1b24829d241ad57789d2f36cac7ff8c00251bb8aa460c1ae993759282b217f8,0x56b5013e03f119b19348007ad37604509f21e4fc400c01a8853feb421fd15a10f95f5a10f18006d9a580e10fb61f382e4aec2ceb03581b84e453d082c8fc20f0,0xfe44a761008766009d4c6bd79e375ca33f28b9fe1be921c52531765165240a594594e971574ab2ba29c5696ea87ccd99a5baa1ea1e00158c5b803019baa55a6a,0xf61204619042082a064324a98232a53053232f9aa42b08aecbb8b9037f9dc5dcf3d026f260f240d1637fe43cd872438d9ffe43cdbec8aab955be6ff8227d6afc,0xed87883f844221ec30e5c4d6a6d64eae8dbad24b7cf57d873bc3f41c853ffa91ae4547f0547b7b6b2bfb6f0fd8720803da322148249f38a0ac020010a30a1a07,0xa6b49d716352447036b448dd4912374006e9982177a2e700bb40da6beedac8d0df5478a2650b0c1d1722e48ec9b2d93a64d8004e0f8bc404d1b4fff003bc6b10,0xd676edc5da7fb6bc0e6301cbe4dffd456f92edb1ebed64fc7afb5d8106b5]], by decide +kernel⟩
private theorem c53 : okE ⟨9,0,false,0⟩ (q2.take 2) := ⟨16, [[0xdc1310821041100988410820880a23544e76c88d44a6ccd80d63180fb180f9fb26d207e7f0b95e402d61f3ea3fa7dfa9aebfb8e1b07d2441e6e0c4ec01800063,0xf0800143134fc3e057ff41d1237877d18e3a4c03510dc06a366e6e6aec04ef0fd11b9600030f85fdd82a3dba9a3bb8d5c7f274113a47e79b25d977377e0aa841,0x64d29205f6bc80b733121773e95393547170021c66a4d5acbbab33c74d49d098c7379eb5b1cde7a617e63cdca3f17c983fe61e658799502c84c25266ccd3e2e7,0x9131d7d9f2b509d0635f2cdbc71bd31f073228b8936df8331ecd8834499da900d9832414569b1ab5235639fc06d21d7aafe3638f3e724f8f557d3e25d8374e5f,0x7d3e16392ed3a2bd4ab71455414c72f793d01a2f893c2ebe7c205608000a9e20c0682a2102208220d9765c9720a7e012a5eb8100097355ffe7a5bebedb82c5c2,0x8bdd007be633eaadf53bb54b85fabcde422f30800b30f102772696edad462539c7217bc0a86fc5bbbd6b0663230546c63419ee3604ed8e71edfc5be3f80c027d,0x3859cf5b618785b03f06afb70542408c32084106419e2920a8481186410820c833e081ea98c04800963b11cf6d0b6bd1f5bb0ae1defd3b7ea5377d53481e14b2,0xd80b80f09e7f5959f335252955ca742679722f58bb7e7a00150f5a67d2ddfdd7a0070017108ec0ae5134eaf60e3814bba5af24609e70313b007cf221775f0dda,0x1d7848b89712eeeb5c4bbb9ef807a7830275c6344a420bc17e4dd77c128280984420820c81c87223c9f0905f04a0a0261108208320721c8001198e3de58e5f3d,0x88efe961286821824108a0c813ce463700022876fbc91000263b4000f1af9379dbab177d0a51fdb6c7ae6eec68a0470021e642707be19761eec25cacb0564b85,0xaca00410eb1f399bf059be930a2102f469674b7c4182d7586b735f0ff008a44746baf3a9a92b3587ece3d629a4e5edc4914f5684a120262104228322d833067d,0xd8f953229d828e3d80bb8376147cde41ae94e494bf8b29c906229c928fe00450f1194dfc13afed38f56800243c57c468d3034c0d3034c5d75f4754bbe0624bbe,0xcdde5057199a1304a2a04641082383a2f6c71b807531f360033c7e0566e5dd2530cbb800131802d630c0cb137cde6f796942516d3448310e0f8a05602258d19f,0x1917f8f4f2f7687601a004b0d47d467a128480982420860c82206dc5fb90160546404c411c19160260942414c411c1914ac194f098250501310830640fa66bbc,0x40cae0ce750054321899170d437d3dbbe9ca35d281286811842182a31b647c4729b3fa2e1a8a0654c747f041840cae0e360c2768ddf04467942505023088410c,0xf2de88fcb7944bf2de000267fd63a9feafbff57dc008a1ebe7909c2af5144c1570df4fa86fa77ed21e10943408c210c1518dc7659429b376c88a0654c7e93818,0x276d599ba8f99b53620d9a8f99b5367a02250c016e9b77dbbf11bbeddf73dbbeddf73c013c98962da061e98f8da92f767c6d496239f1b47c2817c3373be2478b,0xd4a359e1cf3cce3f0a3e20dd288e0b74474c4354c18001334bfed52eac3968e6b7d31f02db1f0a36b07e7ca36da1722e640dabb57101c508b884e2c4500c408b,0x34b746fdcafacd84937f541e97ad0189c7304c0c4638189053fe17a5116f1cff38d05ff445bc73ff0013f31ab6e03bc417116f1cff38d05ff445bc73ff0013f3,0xaab8894fd7813763542118e464203f3dcdacfc21963991bfffd5261754c92dfa3810abb44404d10c3c601c95f9456ea2425e460988644d710544d7a99a9bc7cf,0x3f4273618d1bb68de77ff9d78679954d3489019fc6f4a07d17177c566f10000879dfb42cb1e50cbb2627600c00011fe105fdc8f2dbe58e487c7ff00cc525b913,0x8a22e400021ff0e4bed67c283980db1113f976001046bac5c1434440002989db032ee8f608dd68e4f2179affa22744c5e6acd5f4bb9aae85ce85cfcef4717050,0x83ae6f837615fc2200014e525cfd71d03cf27f53444000719ae37129b219c007d81f0b1746281f49e3a9ca725c0000862f6599aba0fb079abee4ad3c95cd251f,0x9a0c6b7dffac4bb0469c62428403e725a4d7c8af88ce34f77c07ad005bc769b208d98f1bc0804ec8e71c524d973c5dcfc346ad5177ed54d51e0bf3c611222444,0xf4281c61796f1f0bf6eeed1e00690c09d71a8e3ea846d3829a78d6e38e743a07a1d30b35694b38a36f1c7904be39a1d0e81c530c00d01a5fd4c8d85133418d63,0x824123829827b4d63adc2e97851b25e63ca45dbe69873cf3cf272d462f9ff511c8532c840e4f311802d237a0c29b7da07f51bf747ad78db80e64679af7eafa19,0x5e27054752f5a002c0e4383804ee38d832b30bb8e41389d31e43b1dbc7a6e3575b83fbf2e0fe9d8d3b1a7634197a96ef9fc36f77065d141a00342607c94edc29,0x1027c09cd18a5556f487bfd65901c17be13bcbdd81e00000129239bac9ad793b003c400041f4b531a5bfc12f16a949265935bee4c01358f000a46cfa7243f628,0x1d2d67286cdcebcebf06bbc835d1f45e89283eeef1e1f141f470154d326006c6797351aef84298d894505be542d8c87208385e8d0728ff82aec69cb8e5e50a9b,0x2505023048210c190ffdd90574313b307ae3319f4bdc1dd36e00efaf048880d7dd8a3b83177651dca0fbbb002e4708f0c7c21c59e627600d85fad61845322964,0x476e54fa0714b442ce7c3689ab44200014f2ab5b79bfa26c87ca4a6e694e0fed134032818d0c8b36c7198e2b2860542408c1208430645e5f5ad6b8e5110af1a8,0x2fc0606602c07b8538956b15a55244d2795c93cae49e526e97e1b62990f0a9be0104b6c6c691caad4528ea7c3ae2602a0a046110820832000029db3829e602d0,0x4809d4305f0639bff6360005cd1af37f229c9a542b04b446cf9dbc42efe1a2172956804853abfe8f6cbef62aeb8f086040c0ba0076800083d64d0dad2deb3c68,0xeed7d481e207bb51900e463b7f800201b2e79bf910d2ee5121960968d088b1b8d0817610c297c74b0277062a85ff73f67481e24d2d001def4ef3f60a96ec95a2,0xf0e5ca04a1202611022183202509013088110c190412a4b607448c071818007a30baede32c24663d0b6792ca29440dbb5ed7b5000f47800ddfb13e8feb6f8481,0x1918ff15e51eeed08f2db4292011e5bd42405bb5096c04781fa4c889ac12ca894ea4201868fc1121220e14a53c84d6f38b3e936a75ff2721aba9c408fd3810b9,0x430646e628b4e3ebe17405dafb69b580ec63005b06001e8d3752d3a8b74814928b709b2516e0004068b372a9a67ae954d36e4954d30003a31815090430482104,0xd529f3f82893755c02958eb5b52973776f8adc79adc729419621a751b2a7ede3a7fd238a503d6f77ff7d40f0000b3518da725ddeff3bcbb85c370941408c220c,0x6b4dd23e0a6a1e19294d404d9294d40001018946eff0a7ae9e4049a6000746420aff3cb4918e1c8e89450]], by decide +kernel⟩
private theorem c54 : okE ⟨9,0,false,0⟩ (q3.take 1) := ⟨11, [[0x628bb2ef9f7dd650260c62e8c503e8b898131ec8851f47ff947ded7b5ec128281188408820c81f0d177b4301f11c4431547f3c8800053e0136c8c4ec01800013,0x66c910dd90e60a8dd1b71346e43cf36ff44928f53c82a220260904208322552d663c49002b263449e318f682e268dd1b036dcd252946e8dd1b13402809f3cd7f,0xfab33882b6b37a9bfa5d977afec5d76e790b3cf6b787fbd9c979011a815ee3fb7f0266a72a49aa721b3c0584b9abc185421eda2619bd9ae014fd1d463c70064e,0x950bd7f13403c84c1d5317ef61bfb28ec1e03aa4f5841373b2d8ae207c0f81e2a8f6cd110000a769b39b7a367f9c4ff4b7a87f4b76a1fd2dfaae67a29eaccdeb,0xf98bfab7f334d334d03a8900d66a11a11a40c78f9c93f15772474131e55f7957de55b926e4cc31bbe97a8efd5f016d7346a35dbefcffef535d52552759f2f80d,0xb34fa144d7b6b4cb6aba5bf0cb7625be6faa05aac200aaa35bd6cd5a0135cd2dd910d0276131a0cf409d89a2121a0dd07617e9a1a35df1c55f72ed6c2fbec094,0x278479df074ba13cfca8a5ca89a6b72654a249bfb2a5124d9bfe55c2282609022082a16955d2dad2b9bd4a2d297ea53358002b98022b351bee5ddb94b6ce2a5,0xdbc1802d134435e35e17947a00a4c01b8b425c0b37c44bd25b5a772230173128b98cc1ba5600b131fa05058d2c2917426871fb5d29c50234abad192a93078f43,0x69b5feb5fe4404971c561c859a5a294a0509db12be103ad5b8481184418820a8d5f0d6b7cb1cc8d8d92b392b1b757c282d70ca3fff0dd2f6903f52c1e73530c9,0x95bc52ad2de9a267a5a5ea5b617a2b93f185fb5a8c20003ced0370e7bc92a44065a4e360ccb65c68e59f2ad2a9226aa489aa921284811862082a18d0b4af0e6c,0x55326591bd050bcb265bd404dd425b29a814d425bb5029a8047000a264c4ec00c1c016a183e77c1e9ccd03e54472a141f49c7766ae16021c4da784c469d71328,0x249affc69828a0a6405a4ae7c3ddcb7d9638ef59d2d80ff73f4980172191e19592e0a9ae0d1365932c9c1fcb67e08a09822082225ba4a504504c1104111a8000,0x5028e81e005d4fd017de6443755246dc84f5a7fb25eb5a7c24193586d4fdb61001a66f7be7c636b48d15ac9868e11fa7da121242704b7a642090515ff17c466e,0x89a11e4b2125d41fb35d6bb3af2590f01cee4c6ff0a4548901cd3d510387e3022026001e4f5f9f6e1ba1814ce2c9a2b3ecd5f719a4e32d2af349d731a948ecb3,0x2fffd2b2ff951f3ca52063f49a6a94a36f370902308430443445a5e96c68b996e717304a1204418220620cb4980011ae3f4096419afeb36757c621e5c26ee6f0,0xf153672458da3ff8de326d800692788ae5e465e487e2a6876d1a28738e3c231fe0a04621042082a31e43b04b6660dd7cfdf3d448485eee43cdb1b3f9b0d0e5,0xa91b37ff19dcd17b0034208b2daae14128480986410820c819723f1f0a4ff514cffd6b8089330033e72a81d1a2bb196c56bca9ce7d14c87ea62923132294dfc0,0x2f416af62559b70a1b874f1f3edfefc75e7ecfbe83f85706a89cbf6daa1188f200e475ad0c73d803c73702375ed807014307000f87afc63615dbfb8e43f9a07c,0x7750052871b11121250039f43cb45e3ec8e558e54b44736daf39697944bd600bbb991fe5e45c566f861b2da06fb2dad253b2c71ab4ecbfcc41a5199304c26822,0x8b49d48bb4f8a60fc4526bff88df6252923780ab0981408c1208430640a4f42046b3915c8c85cccd172130480984408860c85032166f00ac72711ca4b72a26c3,0xd39765535880e1045a380e1045d6a036779bbd80010930141a60ff61842f35c328d2eff14e68acf82dc982bfc5a7df09ab23fbb02355f4fe8004030033e6282a,0xff0a000dcc331dbffc11774be6bef37e38aa3fafa1f28d3a90b7e42a43ec2b9902bcd052e7c00489b4c3412a39839cd30003279358449dda7a34ddb68aae5534,0xdff4acb51f4001b9887220f6e2badefb18cc670dc616236153c934930e3c7cff3c24b598d0aeddb5a66f2dbb8b73f67729b8ed0a0f2898002dce6857c6a730d,0x6e6240ff69799bbcc34e0b0883693b183c4988acff009e5bb2f2dbf0d14c07d0a6036e76da0c51fe98e0aa4282a493de4886809e49d9ecbdc776f934d0af8d,0x104306458c06c2ae0120262d45dfe29cd159f409f39db90cd7f1d8520a5dbad1f528d696f95051603072cbc13e0ba4db6338d20a2771226d4acf14ebcb2aba30,0x35d9e21b66ade6f921a25ff8a468a2e69f0941404c12]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c55 : okE ⟨9,0,false,0⟩ q4 := ⟨11, [[0xc8b2a19dede2513ce07e7aae96ed55cab84a2615cc4c90fff9c7e2cc39a254037114a2871aea24a52e6556eec28320ecfff76210cc4723427fbcc4efc189d803,0x490551e8e28500e3afda1c912e7f88751befcb4779bc94ab84efd1be110fc6e281e23976f154ff90da5e2f13054bcaf231322a3bbac913bd5a627fbcedc001cb,0x2b442364acf13e30634754e1d77e75232aa9ae9d85cc1c2ea110a366a731de765a5f41a935ddb68b37df722aabccd0dd453e16b55a6c96ece5a4a2d2d275a280,0xc308084df94547010991bb9a536cb7ff29947c4796fd13e0e627e0cc55580af608dd64297ffd2f8c340246955c6072c69a5bbf4088893abc30a2445684d28925,0x44ef19ae0b5e5bb42bf2f680d6814cbda035a0fd8b32d13fea6d3d06d4e2589d4ffb839ea99bf02b0d54c8a94cf3f8a1dc4e46f5dbcd4e6313b3060e18c36186,0xe2068d5af1416a68955ad62e6b6621eeb88432cfc35976105a596731ae21f34289a68e71f270627794edc0179913afd510d5f2dd04b432f682e3ca65e1bf7e7c,0xb13b3a76f9b1cf869f9d6456c0c81009f9fe7c6be39528ad5bbbbf437e5faf04fd7a4c4e5d8e6887f34bce551aff7f8e1513706cb7a80b7706dab8f0a532f684,0xeee49826c6ed8dcd2143f3fcf76ff1ab1f8f476346adc687328ffff04437dcd2d8586c5b84ecc9915b13f097f9e82dd7f1e6860efc352d35eb4d7cb68a70ae65,0x323d96c780f18548b1ebe7034b73c120668a5af9cdfb1311746fd3b63c9ed27f089ab4b03c3db80ffc8ad0e5697cad4d0a294e71f27076f9fe7d8d64c96969d5,0x5f1377314e884a1204408860a8b44d292509424088110c151e0576d9af3fd6358ab3f736e6c44d184d0942408c2204430644a4514948d5f2d84a120260904218,0xcc91684d82e5226ee6547ed25d43500a3baa4da2f231d72d3889b206e64929184d28925229fb166051455a62a6a701ff1ce0a8482182410860c8ceb9d73ae759,0xd522bd4a1113b2a7882ebe0a0840882088365fb76bda859cf521a3fa89e1731c78c8d78d712b1b343be98c1d6c01fec9d43189d8636412669e9292b4e226c1fd,0xc8560497113b6c696349bab25c07ca96466372a2626684697f1c6f1b1626c76e01e11785e6799e4d33d5814c396317b26d1fc11282aa7e961ec3775f17281b8b,0x3140ac60e97689af6268e44a51995f337fe293755c27a3cc660fb15ee026b09af1319a263328fa60a0b2c96078a706b03d2dad245fe0c58971d8c025bc412311,0x14a9c508d795e4bbca8883c6bf17ad736b3d00e00cd1b3d9608f46281dc9b91795e4619131765c3a0a4c10d46964b49cb45cf06cb25fb485a1e08a111dba7f49,0xcb6151a292dca244ea90fc97ce0a2c3d0e2b4a3c736b4d9ac812ca5bc1f5a29d19c29f3a0bb450b41e6e3aa216188645900c1d6c3d827bf8f67d7b7f8f3cce7f,0xe86896f81c289d8e3213471b5009578ad30313b047e7a755e68e8adf2c6ff21947e495088b2119084ce31fd3c8ce319b7af1fd84861ab73c386697f9e8048988,0x697d996675fab2ecdb4f17d6a36460731a8909e8b1323b70007212972a9aca9790d343bc9a107902cfdcd8aa4aa4aa489ab9a00e944632144ec2990db956b617,0x7e31b5e75b1fd3aa6a7573ae751722e6186a02d260d35ff1c646b37f5225c6d742628148fa4a23092b5381c48e653a16551f836d86e448c84f8419358261625c,0x62e14d9768c06976f4adf8666843e5b9e5515542d98900a4e3c5a9524a44c595495a450ad9e5452b1b1aebcc3db83f6689a68981ff1e35fcf1b2a225c6d74269,0xa0513c344ad13b0273555ed7e852ae121f07ca8d50ad2d334043010c04bc809c028160c6abc50651bb509e78a090fc87ef8452a89296791bf1ffbd3f98662bf9,0x6feac380eedeb8e369af3cb80e4d6fe7d1f1ca8984eeb9c6c198ff11f4d8ee6c44dc1f934b70dbd31c5cf3c13d8a7fcdb72522fcfa3937345a51d6c098dfaa98,0x33b734ac980d51252ce0a02fe1732d814b70bf8b3c4e8388a33e819afc7f112bc3f00e422b8b84cb61354b84d2a8a05f361511c8ef77cf5fa14abcaf20275c37,0xe757d634c33ae75cd69c1959c2e45ba5b88b929bb8c8bf861541d39f3c5ddbc343fe01b7d6e976ea9aebca8fce3154c2e1078fec1fefcff3f8bd1abcfdcf29b,0x5c44db4829d8b74b714114130481104150d2786d69ca29065144c14c7262cd9cfcff3f1684036df1e76f6cef6ce16e9c9ddaa1722760cd2f1e5e42e43cdb17d1,0x4d5e963d6a1d8a0a34a521f970a]], by decide +kernel⟩
private theorem c56 : okE ⟨9,0,false,1⟩ (q5.take 2) := ⟨17, [[0x9446679e020a198f29a36a227d727d5b9c6ef3721f4312ef783e713abbbded5831de858529830c37c52645ef091a803cd8aa1bd0a75e194eb63b4a758193b183,0xc138aa8271ae44311df63e788d9f42f902fe406efda01bb1cb2cf7cdd61e19bb9bad74608b1e002eb7a0af53829d489592a70c6f37028a2c6324565b12af6f69,0x853fe40ac24b149629480e681da7385611a32c337f6fcdfd25cac6184141509013108105402a1202621020a87e779dbf4953b7e707e5f5ca441942501e0118af,0x8a2666556ca1679d3c0603c565e494e4f87e85a90c44f26bf2002b52c7822aef01e7a3c21e3a01436fc0edc6dec1d65c03655c7b52fbe804a0a08410860a8283,0xaa6c41659695abe5970542a58012e7e0845f60c2911b7ea684e9558af09013048410415032d7ebe832a3ba1958275cd860783864222765bc796fc64a04f3dfcc,0xf6393361837e68e0b7d0c45409a5ff409e41d8f540f6607ef037f43775f221437ddb756086df89b210d423f5d7e02eeb80bdef9c006e18422f67d9ea830d2163,0x8a22ebe4f020ec0d213ca13b1782800213b15fcf5812514b4b76b0f7adefa4ead1735a915928eb3604f34c6427c05efa07b0cc06b1c7bc40a6a1f8610bd93632,0xc03f0832b31408c1b81b36ce2f915f75fc43728830786bbbb30f82f535220a6b5a7029a10bd28843766857193b6b3f4e88afb363b616731008b27cf6b460ce82,0x8323c27bc588a0a02611042083222f44ca0c58f88856bf36caf651440f1fcf4073dafb3b142f5be1e6800003cdfda1cdb86fcfc0f005795a3e329d6c7694eb03,0x73e3fe07214075f01c3721b7ab1b57d986871986859761852292ddd7406e940ed37fb063219d0ae8d1dd24ffe497b46a9c20b5337472287bc588a0a026110420,0xa826090820832355625666f4bb9aa8bb3345d771dc7705d0011c78be60e9134bfbba8c7b0318b29b1912ca607cf4135dbc70ede58a813e9ce4ec64f9f05ff154,0x9e67989e041a8199226ec2bd3a209bb90fa13cf0678676c725ea511f28502c2d14a285a29451181304821041500588c0982410820a8118130482104151aa88c0,0x4b844eeb86a254bc273577c635e204ca9b4dfb71b07f0b1c1e853d58fec3414dbc2fc27357647372724e7bf19810104df1a31d19c067930f24a0b6ad3b714342,0xafedfc76fbc0afb041d466b275e801119ca9813e98c523d64d578f78ef59706c4e93ac71d0be86fdaa3783c6900de0f1af371a27618c7d82a15b6bd3e0e629f6,0xd839ce7c6bdfebf009121ae89eb36e8522b023d788b3722454aa00000ddddbf354e979125cac7694eb03c6bffafeabe76e57c54162eb7882e11b70812da2ef10,0x9593e6a098e4ebce72880c673a80e7b1800dc0785211bfede57fa3db69064322bacc797d2513e595fa3f448d7b32328225fa96b824fa377aa74bc892e563b073,0xe8d02b9467b5b1d4469be9f8e6b77c00c28cbb0739c147548e433311f049baa0bc16a293fa1acd144e93bb84b86a5c44c4d2ecfe699f86a142e47185659a1d0,0x472ec975ff6411dd557ff8af11d6ec37da5417c7a3058c46f68ebce7af289f069636edf445244dad2f26dc18536e0d94a21b1a7c19e97b5a645113d1f1482b72,0x6186ec8a8f6c65b5c4ec01d9e445c0000194eb032760c6b0120a48eab5d8536e0c29b63ec29b70072e5f8bccd6ed45e7af65ed5d3ebcc84f0f9f028af86edfe4,0xd472fbcabb6791cf5203f107a870fec7ff86ab5942b72ee0f0f6d8282c31bef5c3788281135cdef871bfd4e39768a8f0c9c44c6642e701ebcccbd9bf61bbae27,0x9dc4952043166161b9a9c96e4ecdcc794d19f613b54451ef794bacc85e32ea91e452165707cdb05e54cb519cb0a56c05ec0194eb23a6a56aaf1296d73323fc3a,0x6c4910d63ade44b9e78b5038891346a6b18f2c10e8d41da8c2f1782e032ef9edfea90df8bedfcf1b9a8627600d1786d88efc030fcfd9409bde93c7a379182e7a,0x1fe0d1e2c6a4dfc9bb2f659ca381ba3ad91cbfb65a1b788e107f8edc1fec1c9aec9f48d90721e6dcf874403493be828433ecbe653e0ac3c5a579c6ea2984b98f,0x1bbd87848771321c2505023088310419121c250502308831041905386618785ea4ada140a3a8c33808288366a1c8172efba57d82aa863c98e1c7e2058c47c78d,0xdfe2631cab6612f2ab53a6534cab2c499e4c77d31c870775f070dc5700f1537f4c7ec189d80373df08893d8adeed5a80fca1aa74d63fd8ccbb35b4223afd0612,0xc7bd11f4b018007e4fa5f25e5bf447c13d9b9a18f787950382f0542408c3104151340bfcf17e2ff0b41204618820880365a0a57201a4cc2c4b6f1b095827c215,0x7e400788e0b8b4f584a0a0460904218323d9c92f53627e6e426008b26257dc2e32ec0e197c39ead422de75ccc0beef62cc0bc17d296a35c54d0dcd8307515af3,0x8c120c410644d04a120460906208323c14c6161fe161433ac0048990a8908a6dbb02560dec01bb6b02f50226f59c81b80b3d32dd81a1499b33518b0ec000c1df,0x674d8f46f419833d363d1bc00a1cf859b47cdf3e772e1a27402a3076813b63e1653ac0f5c6632fb778f298ef1a11ea24882f5139502db93f3c8718d707094240,0x6fae70a0de84376148d8e4bfb5c476354351d39237bef4df8ecacbca7005987014ca9c00d1262ade7116f9e1973fc27ca5661caae1e987224c95eb1e61ebf3d3,0x20a92f2da7f7bdf369755bbbc11bf9eeda2a3fa74c409dc9caac7e69f865115e8ef37c4d13a015183b409db1d7bb25bb700c7b1707f6a9741fbeae5dc5998f97,0x627ec709f4c29529f7a6077bef070dfbfcf0b4737add8f1267747378614444618a8b872d600de9a3e1dad84f2ed092eab7778613c2f2eab713c000e4fdd62586,0x9c66b8fe02d20020942404c1210430644dfc17a6e2b572efa6e2b3b56e17781630a6f6d3f49b12c76936395e45c539a8b4813276187c2ca7581e015e3445d801,0x879c62d25cebd47d2de525fd38ee0c3089474c5f497918c947f8cf86d1a9367c06e14accc7ed6fc34eeaeb2e2c7f5c2763c89febd5997a503d95184b6b8fd276,0xb681af377afe1df4064f758f83dbf5aff55a055bd6057d1ebcb9ae23c5f8744f6b5a93fdd959963761bd272620cb1eb592b29908e851fdde308fc8e3e3f947f0,0x2e7f0a0a40285cedb4c8ba4abf742e2797ee82404c2210410547a2e0039c6535a8d4617bb6f9c003bfc97fa7252fb5af9d9de80dc79413ded190686a3b61a991,0xd79f470d476032d30b2f879e34ec50bc4a89e178805dac8000971f0a081c6f4c50b969b2c9e13c379d0b8de00330662ff8e7d10de828c166dcf7e5c2e7f07e5c,0x18347fd24e624cee8d476c073e3fd5097c5ae47e3d10a757f9f7d8117604b24f0259e7afd554ea54b443349fa39683860411171fe536501497c32761875e292c,0xc11045217120c2204609042182a3d6d4cfb43f7ae99590b9c5652185a692dd745c96d0282e76a67d01b340d8302ecff0ec14c4c3e79b2e023bf1dfa415f3191,0x96f30d2806ac4e3a7a207532b51d4ca41ed3217017e4451e79b6528db869688a7591f3ca3b6039f1ffe1e6c01d17133db644e47ed0bbd9b8963d6c3602308811,0x558d8f52e7a8af4496e3900d21ff46ad63802811e75f1f1ca75c25050330882104190128281984410820c820b4721cb9a41cd04c9261bbd9497c346d2922a649,0xbc3df0542404c4208430644c0a0bd154fd53fb20942408c210c150525388e84b31ade6615a22cdc8786f9e3cec770601b275e61db02cbb8ca7591fa14eb03771,0x74aae6bc98b5c9bec95404d8f5b1697bb13af0041314aabe7cd672701a8de9d15d655565e1c47964b871009d47bcb58e695d115c3861f67e8]], by decide +kernel⟩
private theorem c57 : okE ⟨9,0,false,1⟩ (q6.take 2) := ⟨15, [[0x6aff239904d4e874119fe7e7919e7dfee9659098f146eca5b3205f9468508833a43fb9f3dbd7f6466f8854be428693d351897a5236c3c844ff40ca758193b023,0xd8419e41a140226515bafdda1176fe525f0c794d1fb8d78a7a04d73f38372e81a5383782a6e0054e0f2a07634f230aab4734514f82000329d6c73560bed2cf6c,0xd109b070bd1a9786fa94f59581b3a99206bd0b86b813b431a047a318f126448c899e88952257d49e4c29eb81c4d014f465e2f5a3e79057e2b283db9763c3c8c9,0xfe9ed387b1ec05c54d32285d531b21a50cc5ca59c557f938abeb8705e12cc10ee5119ddde9c7e13ec478ff0d1358efb073dbdb0f0da40a39631effb6fc6d758f,0xa400800c528f403e9f291c0d57723ae4e91ca1dbbd373da0d84fb99b2e2ee17bf802183b71f8cc13f307f66aaf3326acca586bc9779675e2c68a45eb2917fdb2,0xb01a1302a1204618820c827a68078b9bc6634a28408fce489e423c6cf9a660aa8a537cda90a3da553dea076c3788036f30b962facae684f0c25ad9b7afecd9bc,0x707f0855a9fccd9bb04cde4e2138460941408830540e3d80a724004898163e102f5f5db32fc643202ca067e5a402a849bb667d19623295df60eae8d13b4feb99,0x3f169fb29f60e01b3cf2da1d0d5a1abf4ed713b1a9e55c9725cbc2b4df729f73401b44e3bf8cf0e8fe007d4c9584ac355782a7635b05342ea81ba03f38e25cb1,0x8e5e9bbd30d8d65ef7f8d33439760727f2d09c746872c0e802a937eac7f5285cc817e2e7b59c860276464f6a0d3aeb2c4c0653ac0dcf9bf49fa77ecec2f41131,0x30e2f439ae0fc5e4db1817afa4a7eaf990a3274003ee76813b23e17f71ae2b6c3fa942e64044051d670c04ec8c8c675979dc13108210411119610ec006445fee,0xa758193dd23c002a580f9f5030d8e0fcebe51d7c5c04af97aefddb892f5c3e9c7d3bd09e4637e34432b2e5dbbf8ad3839545e2f6308ce01504f81d500a46f91a,0x47cb5815f955f94bce57a8ab769ea5337250a0cf30d2f5819ca329d60635e23645474b19475c4ffdf3def7318becc7cb9863c8df4464c9f83396cc4efc1a75f4,0x7690660cd283b8b1b9ea8fc04ee0da786344a8dce01fa6f240fd9a159bd432ef5d907c3c98e35be647800a83b0447586707bcbb0f76009d69bb059a07cdd1f37,0x79e26b79ce17a91aef71eb40a381f0b0285476e0025cf1776f658894b382950467aa228281182408820c81141408c1204410643d57aaf56074dfc28a073a8333,0x43b1a027c6668e80ed5f01c2a352d79547bcca09bd861cdb0f87ea795a50c10f1e7979af7013bed6a28fca66f4b47e29bf6827e839bbcdadc16028007831415e,0x96b44728c3e0bcfb3df40fe3a021163fd8601c31bc4e254441f381f807cb0653b20ca7581af86c8630a6c16843f2ec97f697f645a1c71e68038f27f34c79a2f2,0x58f6fbf4a03ac9062a81cd319eddbfd93e4ac3a6b8e1a3a3b343a00f68b8711b33863cb6eb9bbbeeca2275fc77855dd6751b539d73ae7518b2669cf33cce5b2d,0xa3a7f00be6903e3200b08f8bc99679732130e6fdbe9b0dedf2028128481982410820c8461014ed540caa00000d8787e6de6da05410c890f9ece6550a7ebdbefd,0x4504c12084105400c08a0a0260908208320816a95cf248392970e3fa800238ca6309ff0fb2dfaa005460789626630a58980f2d83f9e3db220eecb24cb24cd31a,0x5854644188189eca5f73660060ec0060bcf30e4982d60325a7e08b8029affb0a7dc1bbc124c85ca68a2992828a6e61a2866330e5fe7a0f0850219b066c19b008,0xfc6fac5f4cd91961c60dac44d67236afb30c39210b31cda984c0008d32f78fc8a5a9a8ac331b8834b4307e78abdb1db839357931ada157ff4e0c6c2ff46d48f3,0x5b1b35552390cc01230c804937a8092639cabf31fbfd0dfa32d7a923a5e9d7ffbbb7bbaef947c7e4d77feebfe87b0418486b00ac2cf002e73648fa4698ef2abc,0x6408cd52b50bd8d02e5e6cb915f27d1d69d392523bbbeefc321fb998604d5499a06eac6cbe003a35c78d432190a9e66ef5fdc35a9cf90fe0d907ea8600000ca7,0xd79122a6ef4153d05e1fd9b6c839e14f5294a3ddd36ba0fc0a149f0d641ea7bfa9eeeafcfc181d6401b59aa13d8b8985930a4a517545c386cfb08b5400573e1f,0x311939225d489f429b81fa2c4d8e5d15de10dc18bbb7edf42df0f27dbfb535861e33c0477e3bfd24b12e0fc006ece47ec26ee6b64017337050dc70d93120083a,0xbe6e6bc679b60e98d1f07b1c87220e4e5f27d3c3c9c4089fc9b700d12647c5ba2547934dec13582bcf8697e5b200478087e11cdd9007d1d403409f09d9e9c462,0x1e101ab3f9a253da253852f3ba6c964c970bd35d67f1c53f999093b033cb440f96a3964d0df017136b75c489af7ddb89283e8ecb3f35a6e841043a5110c61cb7,0x2390a41cf5984d9b30726b04d635978bd61ebc13bc75468317e3079e4998540bcaf986c64dcdf40382e165b88f2dd11ca38223944ab2fdaeb032d67ad6c02957,0x98734c08433298530a60ac90a8b86cbf19fce3de1dd0ed0ee382a249fda3484ff51ff41221d04a8c13aafc1208f6ce8c796dddbe69873cf3cf272de783539fea,0x84d0a86d446b70d7b8784225f97ea1acd40d8d744947131ddd2dc5c0ae49d7d6bc37fc8ca563e427002b6264ec04ca7591f3c5dfe3af27059d2dc50294d7e085,0xcd3fc9f08e603c33001e03c9b8c67268b1aa3268d7fc79c4eb7d4a618eb80f30c64d90b194eb8365fe93d8e038e28d1ea977b048cf49c171df6bc2f70d7852d0,0xe7aab91771cf54006e9cd6252aeb06edae7aedaedc8736400329ff20868778c9d809f400f679475cb67cb1324042cfc685ec2a16007e0d530afd9d6759c14c80,0xb357bd3f96f128ba58c2ed6289e230000018b93e4932131be121e43d9e2334a267313a1723aa954269e1ba0867cc8cd145a5c0b4fad2719722ed718ae4b93d58,0x783fda07542d3a0c0739057c1dd801b89fb4213cdb73746765bfb6d4b51f918400011cc2ebc6df6c202a68449f826ee6512a9200e3cf76fee1b269aa3fd8039,0x9bfd9fb368cfb300af453eb87f125ea76f492acb1f5ed6e89c7ad1f3d89a524b83fdcd6f0689b344c0ac8cdf1c1e1b9a26a383803893f49a6862972a9af3f8bc,0x236d4ce82686457af21a86f29490d407da8486a16ea0008a0ffac4bb012297935a397601360f5934e5]], by decide +kernel⟩
private theorem c58 : okE ⟨9,0,false,1⟩ q7 := ⟨12, [[0x539f54b401e0f9c4c8b44b68888cfbcdea81e6fe547cf2e7c36a93505c16b58834963e957b1ab7a8ea82b782f01596a0cbb0000f4b072360f9d4ca764194eb03,0x82bfecf4dff31ca10390db67dd7059bff7073c28a1a54cc83fd34feb12ef2c625382ac166c0797157f526aaf19f0f3f4a7e81835177fdeff6b7039feb9ebb614,0xc64d74d731e44646689b9772e359bd65000023a7c294e5f1a93340495bd4cd01256f34ac00031bf7865b96e94fb9740d196912122628f702f9cba479ac3634be,0x9c9a142a769c0d69acdffb1b887e5a307e781cac541d392ca5978666843916366a8e90626f049ae4cd27c5692396523a7f2a7ca474fc53eeac8f8993f300050c,0x50bd31ec0600000ca75b1a88870cc6835e980249bd404af3ea024984d90f7451a1ae753aa51a1ab32755a5a6cea0027cc98ac961e5ee3fe72d468415d8a13fb1,0x9825050230c4105403fa61377360ff37e1f0c2da3c9e806bb314be7c7821201e2b88bdf8be29c9541730e3ed4e4fa1431088f930a44c7ecd0baed8bb9e1baa98,0x4df0f760c5ddfd941f7a60aca0fbd37a6516d089112441c1fac18be6c84d90b444614cf33c89af451fa5cdc2e63c3e0377607054787417a60941408c3104151e,0xec4db6863336c4bf5a05c88fd680c00c58dd0b9c1f8ce2465d69f77ddf76128281182410860c8d652449aa55e159b3c26672d05690624f537f5194a1786d8640,0x25028e3fe4bdac30f499b2a96f77ddf7622444889f08890788e2ba23a88cc2b42a601f771aa1e4225caf12af37b0c6eadea6bebf66a3275eb1dd2db94ef94162,0xb04c6611ee438111a9ae66e3b57d89200000f2f9b0b2988eda0616efe03198dd820921a5f5e41d6544f9469d25dbd22f0b2983f4589b1e22245705f4dcd511e3,0x68d415f2aaf32aaf37b64d390dd63c01627ec4b73e11ca6cd841c0f55c94e35217d775733717d0d253cba1a8482184408860c814000c8dee23c9652fd8078c0b,0x43cdca3ff3ac53bb465c6bf614880ca8c31ca103a585cb502b5579358fc71b7270e0d13783d89ba83dee60b204527e20900d90229c402511c36b421f37954104,0xc5a8b9952c887e544cb221f95130e3e3d38fd4e39d4a34a394d486baae74698048099611a3bae0aeadfd3c89b2dfb2d94502b9940b0bf677176e393c833682ab,0xf41977523f56cbbec3585c0c33ccdff1e6e4c3921ed33a809286d44f91200060c9a5beeda1c71e1ca256895c7ad9c7fbe1d48a3e71f380c1a4cc7671d844a30b,0xdb2ee83a49708f92bc3d227a957d7187a957d956bd993b1187842448b71208f9d65941f100f823da3e201f047b4005d9bd30bd0f2fcaf9774d686f8bddcf9401,0x9ebf49a5a66e8a6223e0c14f114bfa8c52fe00810c8e6d2a7eb03102d2517ba39401e1e4cf85696b8aca007ccd2fe0236e027e60fd8230780218329d647f7427,0xabacb638c1aed0d152ac6b28cac65604c1282811862083219580188114078bf7ccd68a8b57ace57600308ca430071f05217f4b767f22b833cedd018c8db45077,0x44629b05cee3ccff4f699a44160542408c1210410745761304811060881a24d76fc2800071faba282b3584c88989ad27281284619042182a2cb1a3fccbf0c8d9,0x57b6393852a69866bc330e3f8e349c73db3ace29fb68c0367ab7b5ed79e0c123d0d3ebe0a70873364cd97d9375d1d5001e0f34b4f842b538c2e23c2b54251135,0xe7fb1a617fec282bd0662115d0c1c996464024b5864f4482ccbd5a6230bc27ddcfd16264624e055d9b0a26ee6c1f8e0386fe11cf4c38fffe4471fc00f598cc33,0x84738ea670186d98007832a3047868928c6d6209eb5e4cb3a86a036a1a80bff554e53df8713a4a49cd873665000c6359e94372a66f19803ee0d2f8c8645ac8c9,0x738bc6006d0667800fdf569015257351f5f849f6a7ede6b800a8301e145092b53809ac130b12d34bea31b054ed4a51f04d1df5cb7ddcb7dddbf4239737263b5f,0x64000019794067c38ca7589cd557b5fa5b9082ebcfddba2beb7c61674b69996758007856acfcb6398b567ec000773a41c0782bb8e4b48fc51c874628135f19de,0xf539c5f6a341c3e7b9852e4b601881165bde7199be39999bf9b6bb4578c505800080c7c26945a498a2d2bc943db95de159fb34657632ba575a19798dd7c54873,0xf185d78dc67087844dcaa71f0b07ea922843cfb6c991bf60e5c26142366fd0d17bc5520f37c71ed6450ece827600c1ca8fc9b2ff481aa840715f0b360188c5f2,0xb5cf96dfb2a39f3c87cf23144d348d07fb2e4d0a10939ab4279f950394aa24f24d785129b5a74360c883d9e1751141e270bc1c696c5ca33d7c36a7acb7cf0001,0x8480984418820c873e68001498091979fe88977ea5c5e4512c1eb5e7f89a55fe955c62bdc163ec184997e39a10dcd676f4b5ad31ddde3b9a39ec2e0ff7378750,0x48dea674096a826cd417a839f34524ba86a026b03ca812]], by decide +kernel⟩
private theorem c59 : okE ⟨9,0,false,2⟩ (q8.take 2) := ⟨18, [[0x76aec6198b2facc5953e662cafda4b89f81e600f2c835ad5e494d601ab8eb68f6642e5d580025fcded504fb004c700c687203ffe9cdb16ba0ed2ca6c7e965303,0x63946ffce3d7906983b06bea55f52c1c752c1ddb69d1185f5231570d40a04447d51ac149eae04996f7d27be196f673bdc716833449a73c178249ef35ec6276ac,0x5de57fc6f92130076f9eec970bd2efb9b7cc23d86701c92a462dc847e000c2581c7e6c9433089b7b3897789500bafb6106f21e012b7e85071b1e00024c629d8e,0x4be78fb20904701170744b9ad21e39e3f0207607cf41109ecf9c139ad2447620b2528f2f178a4f2615cde8000031b720775c35712a30c6be589b9a29914eba24,0x488b31ddd882684564021bb89345473ed8834fdf385511a285ea947abb9edb739f0796de83a3c5c8157cf6cec8014bc06af2f2351b2fe6d0d753a99492eb3462,0xaf17c7dd63ba400812179e2811abcd1afc27b2c6073d502c6727aa28b20e7d12f21405010ffab74bff76f473e0e71c23c779c53ac0ce7f137febc7b34b32dfe7,0xacd7fd828f79f1e254608ebffac4ab897cdda22e0d1163e482fc9847f270f80b8ced4ab7227ad749a0449fcd3e99ecc9abd77f09e50514c57e13468c7e917a83,0x8d97c606f86075f610d61127d9a7a144cdb1f80fb04e716452cd7aa3d0375949c1e58eefd4db1c4431ec6a0b1e35f2bf6f3e6b80da38bb0ed002d8596556cb57,0x113b40973f80dc60ef3ec271df41b7b98d60dbd94378bcf7c00a071bf0a86db5a8ff3a4b7fe4f8e1063c4a8c11eb0cb15ffd86b032af0123258d244b0aa238a6,0x395dd4016c77da177682c4b6998afb410eecd07218b03d0509dd21e114a36fe0c01f50b508879b0e6ed8ed1f5896d330b128431f2f17b1f237a86738e1063f43,0x5bab1854d06649bf88cd21eef110baa7c2000d8d1aaaaab6eb32bfd186f268cdc835f05ba51fbf945fb91c4e07049b05d6a3da14aa7445244ceb909d066ae0e0,0x35bc200150d1a85835be6c89cf23be6f268d0a43fb5548e5485835bc752275f26bec22538d0e2316e90615dc8412f097a5f6ef6456a51f6eb32bfd15914f42bc,0x77b16ea756b0d36b0c3cd8b9eb2bfea2ba230d7fba0b96e82e5bd9395637a0a0acc50740888814223b3c19d0782110e39217c70a9a0cc937f119a43dde221615,0xcdda7e46b9de6e00cd4c07bb7889540f7a312702e811961c62dd20cec3e19cf0dee448b29707d2e7e0fa5df0d4f2b49cf19bb3a4b2414bcb10e39f06c468c2d8,0x98e79b1b2738e13639c94e5681a8bb5566e9167c17475979fae6ebc22e34642a3abf88e486de689e80da3a56f488a9fefda22a7ff854ffbf2800c70e5578d4bb,0x98c5629fbfa60522618c277e0f1d4db8e48908b8d9983344d1d49168467e9ca8b1ab8eb5f84ce58d9aa52d4d1d891312cdee383ee3f9ea2b42b93a81ff090c50,0x4609feed991e00db4c6e8aa4e4454bc7e02e874f5d9ed67b320c496f2de14a82d4b490635befd135fe9706b0d448c98f1e91a365997c6e8ff051450945189625,0xcab98dd306594c0d7c2c4cc7cf7ee75ea46b3551fb84166caa03bb1bd54f0b90110e61a005b0721c319abf821780d2c5f1f3f1634f956a5361fe2251d12f8ed6,0x302636feedeae3eed1d8e9f276c0eee1e6fed604509e509f2900fb270bc2806d8e0b6cc47b758e68dd815eddfe5c9ffc4c03270feffabee5d89440369ed39f33,0x6873f5e00affbd6aa9f2a352e94e0900c5cb2991c877acd7172645c32645c28dd7e7a729904fb87361e26ec30d8ba26bc4b4bfb347edfd2fedb2fdc5db835f3c,0x31de9034a449185c20639c37ad867fc465d32f888565b718cf3fa14b4f0402d3c1ef7b5d79c4e03387f0b6143001f84f283c27815f9e7f5ed4f3b664e7b38280,0x290a462913018493a73e02505042084305414615cc1513c98b13f1e77d5271696462a9c062497f878c7cb1f61e22547caf51d0901210410447ab33125ebd7f9d,0xa5621564aa02a1208408820a8c925654054241081104150a91276a8fd66ceed53f027d338e41274fe8a8df9db853809c9e1b623943dc2b09ee5e2f1eec2330bd,0x7f6b77e1f02e78000a739f7f9f7f9f233e423967d9e5942c165df1f7887254a9e6a0dedb3cb28536f5e25eb5723218793b185c7d05a61d1fa57c9f2a09f3fcf2,0xaa7fac0a7a94ea53d1b60407dc529c18001a73b41509013108105459b12776a813ea1e02d116a591e4acfe1d0e809f54d1a97803b8139a8f23955146783cbe29,0x284809884108a0c8a54a0cddf6e6f886a120860904228322ad00a51e3802c7d8619c30d50163d43acc2c52c75ae502a2efbff112fec557e32abf193346d78a7d,0xf2617e92ed896f93e2c53c632f832f82bb056f8bd7c4052fa803de2fc3401ef16328d1c14809bb601d82a5df228cdf079b464e264491b84ed97e878482fc7ec1,0x80c6122771c72f709e476038165d660542310811041513b56eff219dd9e52762801dc9f003cd26184bc9fe078e26f8e006b51c00f7b4ca6873621acc2802419a,0x7ac3505023108210c1915ac73ed236d0fca380738318bfc41af2ebcdc642ad7b505be29515a8ac6484299792b58007a32ec20697f530e727c0c68a8f6f1cd0e9,0x4589a6c158654a6d2a4e72c7d876797c9f5d76691bb51bbd6053bbf4676bfd7f56c62b41cfc65ee09f19e56c13912e0a19ce668dc05ee7c2cf91bef10dce0753,0x4304410542ab9531ab24f2829b74f57f925a1ffc3462423c69624d0da1be304c6be57216140271521fb76a4858f59c5001f0c31cf0d0ffa7ff4f686f67965185,0x9b28576e395afffcf9d8bbe8918318f1e339cb13a9b2e85e960eebfabe38d0c6ccc968c3105f9b60e5de9607199aaf0166a2ecfd819f02d186fa22b28c015090,0x3b7f365f955e12d2f5cf27bbe61cddf30a6dc2f98536e07396cd8302452697f5f3c4f758d907c10560b13a49642d9535acf7fffe6cd95fc1cb20b9c9435b8e3c,0x7eaabec1f535f5446beb5ec1c6aaf6ca0b2b8fd39fde6981bed6f7e28e970bef9f6b63314a6fbbc531d21f8f4531c827ec1505023088410419194827ec14be99,0x4bf275c2380860350386bd03bff3f6ffe7f39ae5d6c8cb2981892f9e1e6e1602a81360a8d4c2c7e9538cbea99a4f29d104bf866303c4c99c1d8822802acde6f3,0x377c39a3f4451319b35f0b2991dabe5bef9e496874bcc0ffa2d2f69474d64829629a1ff863b9086e21fd07073d2ff74b32bb195c906e88cfa60a4705860f4759,0xe1e255380f1b7523eac38d0cf8e42cfa83d40b5bb14b52df0ad5006d273ca7ec3d0195ae6007b003ddf0cfa9cc0df97526bef975990bef56edf3c05a4318e467,0x4a57881144ce5901e7ab640f400b40f012c61c62be280fee67b3bb543df5d74ad12619bc2160a8481188408820c8c9006633b4461dda5f0c0c7a79602d2f8502,0xeee6c33eee6cb0acafe381fbf9afb32033f50d83ebcf152d5317ddbf12bf9b178963463fc36f209a23a8dbe53499e3b43f3577075985952cd12355257d5295c0,0xbe617bf9a94ca3a596f7c22df60db293dee39c988f4243501d8708d9ed3e511c23a9f43567855fd6beeac127ddd56a8e52090f7e81f8fd822381d65bef7362e3,0x9cf6380d702114782f9482b375971a1037175f1d7c5dc48bc943792b8926a0de4ae270000134dc02e7eb0f561e940a0417926a348f9cf51963d6c7ad85bfbf01,0x41208eee6cb5bb54ed725cf874c11ad330450dcc03b1ea8254a7557b409afa9ab052e7d4d7d52e7d4d4019a9]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c60 : okE ⟨9,0,false,2⟩ (q9.take 2) := ⟨18, [[0x8ebe664d61c90cec9e80d88b7bfa22de29fcb4cf20402a38c4698991af5c1aae1c12afae385ae2079d2d2762e7e96e3575288685513507a7232ca606be162623,0x98cda24e60f1affbaf2ecbbaffb137c321c1b2dc87864acba2cba06cf25dfca2602e8466a974a59f55915e037a59e002506cd448df62a8f8402b3cfcc75f1177,0xa179c487367bded982ce0021cfa4c452e18b965313b4d9073641c84ec09a732a45f7952167dc6b91077f02e0c78d9fe8422a35fef971edacbe3cfa5df2f2e31,0xba089d8e335af81e6a4fc7291b29f0588a45b3c4bb82117680db7c2bb668fcba06ff01013b035c000452e1ad610c15b72ed2cbb82115e527d815122ea245c25,0xea3ad08e8354d63a079d233e876103c449a7ad235fedcbb1027c9daf57815090131081104190f360cf366e5304f3602c1202621022083205d5d29b9772ee516f,0x4d87cd08a12026110621832252528291f34c8a8e22a852c17684d5a11152d05c7bf41635a1e80027368e84408c1208430542cff1a0276133ab58734b3f6b3fcf,0x10860e85a638260941408c1208430742d200bb8ca5062706456061b8c9737170c1e85c5c30b9e9f9e853f027b034cb2f9d53439b9bad2b5e55f7c7b33c226c49,0x594d7179bafd458c7bd9b3429fa68153d1aa63b9ee52422c0da2c65c7e0fed04ea1304a1204609022183a3a4e019c033f49ca0067693b88a21b04c1282811824,0xfe7ebbe8d4bcb69f05cdc1e23f84482becc79bc49524006c62a7b0d17acdcd10c174eb886efed8f9a69e0bd2ec417beda951e773177856b18a78631b80f8bca2,0xc1b651bff5234a192c8a520fa567e1502aa03855a6071a27e32fcc7f7e46980b0da90369631b86624e7dad5f7f422b618d55420a6c8803432ca606d3d479f001,0xd95281a1e82c0908208220a57b3253d5c1ea51eb973da4945ce30007b31451dad843ecf10f4ad88178a3cb774aa232efb225d8459c3d4c4b635ce4a12804a1c7,0x41c96cb6082d49096c9b091fa80168c9d801fd8242bbe54cc03769001587a4fcc27e0c0f164e7208abee0abd12e3018e5c382f750323c6d1478788db5ce44c06,0xf452976e3dafc38f342202590fec8b6502d186eded9e445ffa79cb94fecb9f997d6528e4729de2626b512b694d7d31bee1bf475f9d7bb6a4338c0d805a9c97a0,0x180e56b91cb036cdca404da191556bca57c71a5ad8eb93b5ae5cce236ef14152696b3eb5733e05a08ed39cb1371a6c342bec09f12ec09efba615f452a8453978,0x420822262299c782a210420822262298e042e07f659704f794d0de01c43c7229be4df8cfb14df13a3dfbe61505afcc0e803333fb2ca627e864363a9b7b101ef,0x393ac308735fd01cb6809411c0a2f360ed8c9097d9aff97eb59033532760077d9375860a68aa813ad253836f1e7778f3b7e777e9ddb31f905442084104402a21,0x27bb0b8a47f3e802a890ad622919cdd885b285719de40f3c936f05e1e4298489871f9fe7d392b9f0fb7e8afdc08c19dc6bbc33b8ba76a5693fb4351c02f36741,0xe91b350e44bf7dd2bec155431685dbed4e2963d7e259984c2c5f8dfdb2dbf9e2c5e4e7f0480000f72043122f5efc6d19dac89006407cbfafda913df8282e8d07,0x40481fb01fa0aaa8cb2981a5f070efe1aa3d22f26c73a317caf90a288a67d430bc2d051d5c7c2d1f5f5c835d6bba8021253f523ebcf01e32339c9f0c1ebe789e,0x6065ac08c91be3efc53194bca8ecad7957d95e8001532f4506ecbe5456066e8f96e9a68169570586a1208611022183215007c47518baa6fc11414088210c151f,0x9877e6b0816f8a60232c23df7603754e57df4926067da716cc7cd8c22a09f735eef950e6bdf7603748c1f681bb91d64ec00cb2981e00172ded40f73fd2cb1945,0x6333f9367f177ffef9bfb07fa2434ac9109421ff496c5087c2420c4030d8d359dffc0751ffc07620f148d3a80109c2a1aff898dffc4ffc97ce7d2495f703ed37,0x80443b76cac2465fa2f709e4ede07976d8fc8e3c7dfa812c2e9c0991b8c1f4e331cf6198e7b0a63c11ffecc4fc3e3f94a3603284cb8d2de49c1193b003e16a0b,0xaf033ac79445a0e342ea2c702bab2ff928c81a300078386d5555671671e8bba35fa060906be019ca3b7f3e3f0822781965303cb51b1c17979bc2c65f4b2e8f89,0x7ff92e5c60010070da16723ddba2ee03dddd9fa0664864caa8aca90b391f1d489ea935fbe129c19b11819c83d63cadc4adf2f4be33052d7da9c59c489d6488e5,0xed111d5aa3fe85256f51e52521a91e8a885668172da05cbe026f58f596bfa73c112abce16344738f6e955b90c561c90852677845a0e342ea2c702bab2ff928d9,0xb9a2b3f659538e6a716adc85d08a0981a352fec45042cd786be165363e791a0d491666e92376c248dd611a1c9689c633a3b49b8d59be58c599e0d88e191af695,0x114a36527ebe8dd1b00d0ac7003716602d7a6c29b1795027c1e7e2a99e454d60c7bddbffb2015c9f84ff607142797164501d163184df01202621042182a06989,0xc187d9f8bc85140a7e05d6a0af99a24aed55202c4951254f6c4a9931fa2e2f14ab63a38d5a6c342b0f212041a3276006ec153d1a6fec69b8308d0c28df868d83,0xde6453879170d9eb85ec2dbcf2f4fc9e4391df5b08c07958c845ca3bc1d662e6148b2bf3951d63ab534bb82a0a04611082083222626fda59e30c57c6070adf1,0x76b9bbbcbadd0c05023108110c151dea2cd3b7d04363334dc05784aafa7c2df4f28937d3ad70a67c2af5bd7b02b212848118a410860c8509afdff5685c1e595b,0x95713c1c65d4a8c9b5a8a13af2ae69f7bcbadd211986687114208696ec8afa51f6a5a9dadf408218800001fba9ce31ed8d2febe78a8c31f3c4d39fdeaf451737,0x8c4204410647b801984c63c274eef4efac5dcf1e6777a005b876941303756074ebe934e3b7861cbe6b0e4de6d861c9bcdb1c1ef83def9f6fe649526532c1bfd4,0x4ef4f9a09ac303f5b29627b3b70c5a10eb547261260947aed4e5b1cabe75ceac7ca140a06f3165de3b3c285e85238d0fa39b68ddedffee0fa8dc97ffdc094140,0x228280982410820c8b39691141404c1208410641de5eec3111e4ce5e8cd396ba613b064a878f4736527e4a73554ce087147b466aa616ce1e3eb293e06dddfab5,0xde17035c6a99e884e04260016249d82c4c26be1653232ecd48d7d82fe34d9b7e0bf91abe1e48771d0469b0ef34d8d361de281408fc7014f1380b7d8ed96ca2d2,0x81b2d42f2801b6cf9a801be5b6f36f5690141f00c0310f8060a4e5320942404c1210410644ae44815b93e6a8093ee1b8c57fad1c85ea7dedff309edfe2551928,0x32a85085f17a4abe617e8bc8cf489c81da8d3c84219c3c60184b000af57816ce564cde561315aa7f2b34a717d006262262262ab1569200038c082610012c94e4,0x1f817093956bc65608851937c6ed1e0dc60ec4aae304c0245055477eb58e5ee007c01af6fe3ebeadde190ddd7fcf043a868c15e37c87d643b058984c1c71ec72,0x9b9017e2cce84cc38cceecc38a87e701ec07af872941c07af8722017de06f658bc4ed46a20b8c6a05023bd95cff344c71abd8f8e9fc3ab5a82a2182410820a86,0x947220002c493b0250d91c61359b9beba3c6b83540e11222444918d71120e0075cea95436407838bbd826b13515186e247cf16261354c6db503ae1b22eed0fa3,0x4eed503bb0507c27b542b808b81982cb7ed79bf053757bf8af7f3ec115b19aff5fd7f35304ed3006904e00cd4c261ce05a04ec412c7de0baa0baa51cd56048d8,0x1d445ed360287e86323ce8c831caf0357f0f6ecb7daf239c7cce72c4f27e867491baff90435af3dbc5715951afe74517b9f2131f1a5046af057ef5facd177817,0x2d1fed6c12ffabd698273cb98e937b7f05956a843f815fde77dd4ad55bd5fa2e5a9f5725c854e4b4ded9f92dc39db4e6e6a8859381ebfb0a8d457d9ad1d45535,0x186a36722f80e5]], by decide +kernel⟩
private theorem c61 : okE ⟨9,0,false,2⟩ q10 := ⟨12, [[0x811e81b2dc532f83f7136525292571226c961838971388262a31b37e132ee96ebf289d3ba58a0b533c99bf1ad4a07bd1ff0a428c005b1c606720cec3d1965303,0x7515a073d882624edb8f35b8e52d2969f093aa6bf090ae898e4b2f9fcf043b6323424d2d6e45e5554b48b30bfa3ae339379b8c03ccd190bb6afda3921f0cc8ce,0x809957d655b021698ede9055226de83a232ddb59194625896fb15f86425bbe00d9878800783b7f3e072175081e0c1f4ba4699b8f62d9aa531bc035bf0843d8d0,0x2989cdc5c62946636c12d2f90b30ef5aa5b4ca9ab8ad675ad29164d4f6c09039e3d121b7ff2100d7b0393a7ac57f59d9183b7a021e6c4487972d41f7ae26e8fa,0xc4bfecf67973c682d6f637e27c4a3bdd4e98854f63d704417886be1653635f3f082fe51b3f8d53255a764eaec7fcac3c52d0034e31abafd52383d524e783642,0x3f91051d06f35bafe735e66c8c978bc31554c314457d9e7028a195c0e107afc78a1107bdbf1e40ef41e11ef0001e763858e1602d8547e82e0b5bc298dde41791,0x43a268dd1ba378c5fb946c03159854617a364b53bc0769440031a19ed17ab83d4fc27ad2539321f8778773af05fb20b79482a7d2919e9067d0c00c48ca13fd3,0xc33fc98c859f005a07890011de023bdc9eefbbeecfcf0fd09002ae4a1ddb05ae0789440630c26547a331f7a96daec947c3f70fdce247d0c02505023108310419,0x1c04c81e264c80ffa79197cebcb05e543d0296c78bef9e1c95435fd0fa103f93acd400131e262958d2febe78a8c319762848829fe9e4566fc0a4a88da93720d6,0x9904fb0e9f64b62e4a51e400290f1e012e477b923c027756825c019b79cf29441a37a16856a4365fa131b9e6c055026c151b809fc05325ee09e33afe81d3127d,0x40fbe006687cf7dd7a5d78f2e6c98551c8970a1704d2929175f20b1773c5f5054d435026a54d41cfc7c00261fa30564524526be3a0882d44f37b909af6c9a099,0x942304830440c10f68d878027be33ab546be165323f3fcf34fce7fe9e45475fca1dce34c784bf538f1107e807f77dcbb69e363d7cd10eefa3871f1ed77d3f8f,0x2b46e5529eb5e0a8480982420820c84b63c49c47b1ebdffd63908000832f63eef810706870250d0230883054777e8e51beed690942308830446346ca2d242d8f,0x235eb3337b2c100bb2fae9abc00749a20804a615468f3fddbf9d04d8e7abb98fc67851516f4a5516f4ec100e1ea4644754c8fd052214f41206611042182a384e,0x9e9bd3776ff200e5f056475827bc3052c07689ae0173ae24198323df898c1942fd59981c63fd1cd03ee6dcde1b7bb2129e087c3c91a88ee93631b3371e4ad4cd,0x46177deb35932cceb0cb6a64ec00ede965915070b08821997373c8c6a589b4a142416331c96747f4060c6031b0f9f4725f4a1b9a1b376b9fc17c83940be993e2,0xedfdc35a9cf90fe0d90acaa7360309bb9818bbb29e9bbb7f902794436862b5c5de266541983250590f373c9767b411eb5f840da435a3242d1713c900a07d60c6,0x94f1e7ad80369c3027646af09af57bb7abddbb4705291d2197184eeef207bbbbcf4cf04016632190a9e5dbec8e13bd5eefbbf0fd920c1f0435fb2087b0215b3f,0xd813fe3e073f836409fc9d6b8a3e6f96f30dc2d71c37b5d7f08481e102bf9ca72f5618094240c821041501284819042082a064097b0ec0d10309030bf60a7e03,0x1310821041903cb37425050131082104191b8e06898ecf4e231188c9c912ea44fa1a9c4f5f3c54608eb5e44c6ebd054f41787f6b5aebf6f052ddfcf7742414f,0xf24da8ca7581ca128e5d85e6c7f0a9ba5dd73b0c96edc1ec5dedfb2894e4fa787938ce5e84475800a132eeb0697c9b07e0c4507d2039141f480fad3df3742505,0x213caa4d5f370aa6e9d4c0211f839dc6118cc8c89b9e52a7035e250be1c6bcb33e937ab4f4d4c87cb62dddd8b7003c31d3e68304e00ca81f3f5ada068b4d4611,0xcd2991012359f0c8c61e0db72a71f8cc1cc5bdf556cc8c01783bea51eeb71c060790f8a08a0a026110421832072273d860943cd3ae30dca8d7c2ca6275aff613,0x5d88f8431729d6468883f6de8f7209074f5c7e7841c5c806cd312e79fca842a1b9acdced8387ed53b79c750091a83af507cbfd140884b13457c908b80fb3c5c4,0x6329d606a2f5c95052f72051367edae32524326cd16bd2ccdc5a199b697a8bd5dfd2d5ed4aad4fe027f073f35409d91c80cc2b9ad4f978e4001c7cf857acd570,0xf3fcf0ef972f8d9188006009fb255e1fa0ff6e0e0152cdd9a17b9755bbcfb7062036eec294f42202d72649933443c17ccd198d3e68e448737e00e1c9df890223,0xe875753eb0ffc2322696ca4e4f2127b4d2fd51014f03d64c68fa9126f5580ecbe68f21ed360247e86023d19698f4ccee4197e3c89262ec24cf9f3c59524e50ad,0x25eb0c51175f26bcf2e134e134de5baf268273d37ad4d4a56b7863b44887f0049bcc626eef44c4aff]], by decide +kernel⟩
private theorem c62 : okE ⟨9,0,false,3⟩ (q11.take 1) := ⟨12, [[0x9b81f9be35f7d9a3bc4cad6ac28439af9be9bbbcde4a9bd666a564d79efbd4c7724a3f81ce13c7cfe2f22396e256f3c28ec068ba4a2817f8f0d40bf07e968783,0x6f26c9b7e75e0fbbb29bae6be519fd8a3a203f2d4f744f403e3754b1cb47bc51f3c7b1ecc78928c4631e24d2a266efc2946c9d981da8c86debd533ac681018b,0x817408f464cbc0346220dd374b484185615057a282144e63f18db4d02d1d1b57ab4746d5ebcf265795e435309f3dfb95f3f08377fb31e24d58cc77f4f68b98f3,0xe435d80b8da367838f6d0e0150ad3589c76e4fb60f36eef41fae2559b895b5a18ac3814a5a69cff75e118017318e4779e5802f00a3331540ff85e7f1790973c2,0xfdc85bf73e7825cd415a10ddd724db8a05bf0762b74712c7217a2193332a8c4c997a54794c7d3614d8bc1587c7a0a1ae224200f0bca88ef5d87d05ee943bdec,0x65717667ddc91d127562fa47562cd322efcde518028a1971d1174d12dd341c0df2da10ddece777705bf13774dac23383d060bce4364dd61b4c9f28c5bd3f4bca,0x4410446008bf91d8c3547fc28e783c6ab7e199ec002ccf6056d9ab082bab6edf1c1e7a9f36b76791085c9e4d3d3a25c5b23c668d18ed2d0f46be7e16218ef1d,0x43b6e0e8ce581d653f8517050d7c2fe52c9b5d1b68f6c632dd30621d83d14108d331af9639e50280658fa971821bfd121185e57c86d0504204410443d8505042,0xac25ac2282fb9af3280bd3961086c9ff9126b79bcc26e61373f1ac006b6d6fed37c86c34856745c620ef88d2383a23054912ff0f18f91d3631c9117c006ef8de,0xe6ddf37886fa4d4e26a698c883a8dbc561cd53ff626b940a09aeb0370042b7537193025071fc3f68a1729a3b378dc139afa25cc90ecd63442448240e9c866039,0x3b465b91d39d2ff1edf1ef786594c0d12f9f843585e4392dd6860d7efb177761f2ea6467d1a34c2fd587e862d0f87fea23922edffa9d7a9d75e45f60e33c02bb,0x88777c383ec70ede84ff8ca2b75a4421e44e331bff6123fa91dd5bd06d3f75656eebdddd48878c5911880c00638f06137d060c324ce3ea2acc19907ca2d01f74,0x2a0ad5304acac95ac550568a005c93d2fb47337c79a09342ef93092e13141142511e71e1626248834a62624a614c199f4dad2918052f18c4d3937488ba3a9f46,0xa58db2ccc541b6cbe74bfd168cd431348c6bbff2da0e467d87bee0615e5c2c9734b7658aca4a7c28664016e00644e289bfc6ccd1fad0fff3e9d93d4c12b2b262,0x681551cf68b84b803534cb5fd39ebd2aaf9134a4c8d9b02d2c7803b7ff3e3fc9887ec6b1b399b48976f452f5ffc667c7c3f1dabe0e4857c072ffe0786d87ad4,0xb52ed9402bfcd5555672d42c51227c71b351f1ec7cf0df20344a3a5ebe4bc5efcebcdd5cc6bf172045df844000998a2f94075ffcd72103e43d90b7b3ec85b687,0x10d686cda4d6ae8fce14d7fd1e15c653ca0d15f094f1d545dda7bba4cdacbbf445a852c8c4c2d0c0ecfb3f026affa697f3e2640df72e5359d36bad39b3f3e32,0x8edde34504502815a9e64bf8c80e8f6849df1df960d93a1081be3387f010c53f9ca26a384fff797dc6b90fc52662d2b99572e6cbe1b97a55962bedbf9c72cc3e,0xbe568f12d0f27376dbd785e0ae910088d9007c391cd091e414aed2726ffc2b79cefb8ad6f31a2d7f57070283998fe5a5f0b277c51f10a0fe74af549ad5d18954,0xfd9c16b845564ade27452ecb578c6803e7bc116babc3c9079fe41eacb20f4eddbb9c5fbdcf4eb3873d52d0542404c4204410643f39e022d4d718d53eaf110aa8,0xd483483666b882609023088110c1910c266c944f191baf54b93529a91ccfeb90fc712d22f44b897b15ea26596a4cc0e01d33bdda70ed3143131479293229e811,0xfa994ceb1e7c46883d2b088e52999d86f32112d2c2a8a8fb845b4feda0607c6d51ba363e28d962e4a3e39c01ae19209cee856bca1b2a8e4762be7545c7c9ce22,0x366466f37d66bf9beeece72a48eece78bddd9cf17af8484f4ecf17210a73f9fc1b2c9b0fb6731b2fcebb28b7769e916eed10eef85cc518bd2b3be5994a48994c,0x5da168e6c1331244abf4582e852646caf9e1b7df9f1365e033ca6033c067b0fb21a52a38ae536ff2f8095e3860ed9acb055518abfaa646e032613dc38354c3ad,0xd5064d51f3c85a00d2f57fd2f6b614b0d677515a0777515a15c9d5f847f274c5ce739c5dd82a6e9aeb357004a120260904218320fd3af2ece2b59b32e52d0ecc,0x911a154553edc07617df6826795b286f8733fa87c20a8c4e0b39d0b411eb0c448d35ab9fe57a270242efaa4ddf86895b417d334f0ddeed868733657ecf409f80,0xc20ae34e366912c6700d95a3b00a4a3c4b5da7aa4a954154ca8e06b7387f2b6fe2f8804572886e89a16c3ca65c19bc1a42ef9aeb359f19ad671b4d2be31aa253,0x5bfb99b8916b9a6ac7715bcb8cd67bb3377f88843f03]], by decide +kernel⟩
private theorem c63 : okE ⟨9,0,false,3⟩ (q12.take 1) := ⟨12, [[0x61f8d7df8a348330675abf234472806b4cfd8926f1bcfc6f59b6c19153bb60c8a0c2fb0a5606314aa2453f4e3f5e7473f95b103c02552058638d902c01968783,0x9b26df9d793b522c30e754da803035fbd4e233db55d04ef5325aeb85a0a3e797ba38fb52d41c7c474ae53e7192b14ee03b4e88d8e35d4eb0654071d953195af0,0x881f185e9d265d419d1139f398968f03b42825844a02b12c65df3df7fcfb2ae35533af53a90b69bc01d85339ce739d7cfc20dd0181c7bf94e4b65b4f7e4df0e4,0xf58fc15288322ee39726eb00fbc4ab30e712b2edf8e7842c1508c4204410544bb9b05423108110415043e10073673c9dc7263f1914f66618535f8452a8954a3f,0x32de0ebd309fa6efde0917f15e5c5f7d4c760a9602d335febf96856e34442a7428849df102a88f6af29124f63d863dbd1914af2806d68c35dfb859b8faa15a6a,0xffec0a4075f7397fe1006f0704f21e259b090e9bad05030c2369fd579d1ee38305e721b23b68dd4d820507a78d50439ce71f2ee704e256e3e16cd73da1829c22,0xce06eb6bbdbcdcf0d5ff72ba056ac75eae7d2f30ad7d34f28012e0e2b3a134239843f80ecf86b5e58b4d49b1af85a1e8eb33f736a359e4615b3b9cc344bb02c6,0x9588ff0e27e09376314937cef9e0d13ed6577a0ec15d70376fb46fdd1ffa73c125bf9486af97d799fe99e319fe99e4e8c678c02934f5c71168e858031c0c630b,0x3bb5714aebd5c52bae01b629664ebe1c4fc1214c6be13ca430cc7a1ad40f673f0add947a2f5c437d838fae251bb8de6c4abdbf45f9f6e7756fb4e63be546b495,0xa24657fc6f9c340057990fec6cacf36b8dd452058032bbcc76d09e07269a95cd7b4519c0006e3627eac76f9536fb77cbae01541993af8713f049bb1ba126e733,0xc3f0d945dc71dd70d512ffdc8d106775ccefaf92ef03f933ff93a1d2d9b66388810a134dde8ac0491337131b896ea574f8cb2d51d390c1cdbffce3d7cdceba73,0x932377cd72b1206594c0ef3a6f5e02454dd2cc4a58d63ef6c63dcfa6dee7c75dd474794d68e74949a69414312696be77c8d0030d9fb0356dc9f0db72408a0c4e,0x10d8f1afdb3bc95b4c324cde815330733e475db57805b7377894a02e1c62bffeec39f073bbb65b059531a2968a5962bf0dff3632f655560c438e5532c0dfe321,0x9ebe448d5e955a6a50170e3c03d3f2ec6bfe34bed5f1681f18549570b88a965116f0d11506e8e4922d6253ff8c674905113911cd9f69575039f8e00003d39e7d,0x50f2fcfa55560cb2991de758190c88914e928fd1237ae000541404841041513f21ec835d1d7274b0832fcb5f5f2c401121a41c851cef9179ec7605260904f53,0xcee8dde9bf133bd3714cc52b2e52602e3e5050509ac8c9bbd18829879ac2c21555835f08aa33217149a7fd37e3a264c228998f41394b75f084a8235919377a31,0xca564f0eddfd3f7e256d9bdaa290a9b2914a6fa6c400b7daca091fa35919377a310530f35879b6088cac54aca5962bf0c6655b503e9537a32aab076f1c472a29,0x14f9fe00a6a9368a07ba9442fef8cb2d4989789bb1a2b369147a2d3c72fa388829f5879940f42550981282609082082a26bbb59c883b5ed7b5ed49e0ce28f016,0x391b1d6095066478a79533586a6ca56228f1e0fd0db6b51db5adcc4ff50d5fc5c0005d851f3dc3c51db58544e8d1ddd23f9a5fc333dce73f2ffddbf97fdb0af9,0x6307d53183ea9e2075881c3010a7e0a81b8964c366851c9e06ee61d9e176a264502c01fee4ac4b1909adda04bf436dad476d6b7fe001725c2e4b92e53cab9286,0xc3479288e0f18f8cdae1256d030c567e595b6890ae668e02c1a0461104208320d23ca7b006fab7e5473c10088b329ad8510b4f23fec328f5634539fc1a0faa,0x2ddb77ac5ac918be99339ecf8e72b12863473a28945d4552228c16a9901e4079f8688fc328f5e3352281600ed39fecc6a9fb40d93baf9b3f9aec22a1cdc014be,0xc605ee14a611813f31a37fe8eb421e2920c97d14b31375def342f358417cb8768e7c437f6341f4b83e9707d2d71fa5800715e793c6959e7c5756ca594acf3f8,0x84438e4848ad03ad11f1cdb79fe6f4510d67d5e35c20c87970ca32be793a2e0bec9baefb012b08c6be0ce553f7f28b9eb77b5402f37180280988410860a8e6f,0x67386be6d46affc28e62e43ef962efa7ec1617aa002d1a6e85017083427b4e72ca1be9cc307958617af57432d03eae983cb85e30797717b07976229f08fc741e,0x85904a12046182206fb280c880ff575bd8d0e6601a7f5fd72e0e03e68941ea81976b7b76ffe57cbd8f2903a2b89ed4721f53d8f63d8dd624f875cf242550029e,0x30d05023088304434fc00d3d859b859b8c07ae27bcc71b58610c1700f63c42e02a1204618221d55ad]], by decide +kernel⟩
private theorem c64 : okE ⟨9,0,false,3⟩ (q13.take 1) := ⟨10, [[0xff585d87a7231769e96d08ea66a976b91aebb66d9f6d97d7b6640bf7e0ae7dfbf59ae7ff01db635c1edd96de59bfe265c1f3e6d6df719a3be32d0f06be168023,0x70cb6180f3c52bc9957213ff3d0fe1d9bff4f36e5c6aa4511c1e291646557efd0e4c06a84a2433b789a8be31739e6c0bc330e6c5d1057ceb54e5d96b1feb3ec8,0x2e1506891a43cdacf172cc7c635604ac65bdf88da6fee14bdb9062de645046cc9545580a84819042082a35caa2ac156130194c3d7ea29d2c8c5d98b363a73e05,0x817b3dd7dddc2e1d1bcce7f14a21a559e1bdb67e21bef27fafb7190e030395273f8c7cb4291d8d6d98320139b752a837d1a83dc8e6e32cccd0218a2f64437c27,0xbbecc2ee34c293b8c0a82621042082a062f4e00628307b3d68572d73c378d8c4979758652b57c6219cb3d8d072a6346ccebf446fab3af83eaf86e11844188208,0x43c682c61718ca8618d66d8977704568f7f8dadf080385df832d0f075985a038d7cb7e90ecc61be852dd43f6b3cb90cc6ba199a18b226a99505cb2e4a23a8cc3,0x2e4fcc5b4507315aa438dd45e82befe03decbee11cfb650ac2bb707f06cdbad0eebc1844524a3f1dfbc416406d089075032874a549c833507e93efe8adc1d508,0x91da408ca09be3482a0a04611082183201505023088410c191191d8a726ee074b5551caacbd26b35365f49f2b1e5f0cb39cbddf1b07d8c77a966c5e705f37bca,0xbbfbde338bf54071f03e725cafed91938c9d7202b6478327c40802ec9d657b529c0cb84178140ac37c51dd369e569ef405f8e38b2db328544697e1b5a342a73b,0x76dfd14d49ac83c50acff1bcc51f38e76edf3fc2d84e72e9aa99d652f6bdba5a9b72876c2a95b1669a7986ff82ca3196eb032d0f068dd739eab35e397ef793fd,0x3a6feefbbc04cdacf59f93eb248176f4cef8d41e371b4c483c6eae008e4e3a7c9db1fcf43f8a3ec0dda0ff2e6948a6a33fea6e6a8957ff976ffa7914406366e3,0x1ce22f488f25b5cffe5473ffa6951cffe9a2d040689d9712a9715941a971595b29685235f0a5b3cf9852d3a901fcfc407f4d3f1a69afe2d5ec76d08fe44bb349,0xcab0a6f85d5aab48db8cf76d5c260d02308821041900c5d28db1b6510576063e171110003660be698d294a4d2069045e5cf7b4b31f1da62e7ab79eb26b0cb173,0xf5ed65679c644f0064673e7615cf9f0c912655359e1b83d9f19d6c36a309066eb084a1984410820a8feb07bbd7e38c290a8c5c1cb20e1c8df0cb39de61234c34,0x42b8ce47df7045c87e27fe70baea94b0b0dc68db2d89a9be3e78b40718656b31b9b0b3f7d80e4dc05708812e3b0ed5e825090130484104190f5dafacca56f52b,0x1832077134dada2340f36b0dbf1fb36827ab1db80f171062065a1e0ce7c7c2eb5f1516f416a3ad02fc1af9b35505facde160f80db0bf661f0f46f16b719e9bcf,0x457c1e43e26c94ab4335fbfe3f9a9f281ed4cddbf641ff2084a1202611060a81410e00f5bf4bb9c12ee9bda615963ab80541408c1210430640e82a0a04609082,0x7d362d6cda5c323067688e96b9b5fa1f1fcb7149d9afb0f7c2b771cd0bd4222444d0c5ff849e305766316b9873faedd1436a83416fc2e59ad8fd2c0c89322890,0x9082183238cd68c2f1bd38c202cd0d3aa5e9352ed6cbe93e5431ab0347397bbc3acc2384e00c002c472188f67cba3967bfcbbbcaaebede721c06c6f31cf965ec,0xe64721962e63448d5f363fb0a9ba251acaa35963a07eb8cc66fcbd405f9ee9b14bf3ddfa68059d99b9903e170daa1a14edbfce5fb1dfb2749d03fc602a120260,0x5f00fb505be29515a8ac6484299792b5803e335acd859fbec0726e03cd9f3b0ae697f530e73021591d7ea47d4048af5460c6a6f8ce7f4648acb7db0714ce6db5,0x4dd32153bbad491d4e0a87a5832d0f0697f5f3d599c2a94b4b192cb585c410b8827e2db407e057dc1413913a0d4418b31f8d1c41897ea4d4b79f1962da30cb7e,0x613b76089eaf5e2496b463c02049e6db1e799e84ef3e1d9ff489301624c6bc04ed876ebe01e0e3c7ce728158ebfa2dfe8c76dbff42c290c49b55fd80aca9f49d,0xac0aaff80432b7f5bd7f51413e24cc0cf8973e7bd13842ac71e05576f0c4dd8c8088000649fb128e26e8bb95376812fd74b2e94eb36a215d5dd5ab1d33eac742,0x1163673e3ea0c0057985]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c65 : okE ⟨9,0,false,3⟩ (q14.take 1) := ⟨14, [[0x242ed3f68c92fabf93b17d0d7f2ac23a1e51249da1e3247006187e127d813f09eb93378e2b3c915869874207ec47682df239dbd2fb7686a168f0cb1301968783,0x6a0d33f38c2e2ccb342f689d39233f19453cadc790eddac9decb5a90effe55001e33bef6e9691174532e0744f185f82ece1aa14562f229c5ae816889f163622,0x13a8996ebe7c633934a3f45111f6537feb2c5634a452192e0198032277c7880f068e6ab2e4b4b65f882f6d1b92d1b71325a37177b0fb5c5db1f9eab91727ae20,0x28ea6550b4163c01a7a6a6dfffef3d4c6b1b6eec926f6f466fae217ac05afe3c57c1c90af82e60020d17f4a5b52906165e1f64b0c2db2bf12fae468cd409d48d,0xfdaf05dd961b20827e463e4001b2c644be5c1d7fa9a94d72017b2128481988408820c8094240cc42044106459a106d07e151768610000ee65afeb65af4aabecb,0xe35a5f86fde53209d06047777e41aef77f2fe1cbdfe5dae84a12066110220832383405fa9aaaaaed821652ba21af8dfa85b76339c20d01a2a516655289f9845c,0xdf49a6eaba6f97c372f11ecb15f871bf0723816a10d6a5524897a2390a6bfe8532e3276f07e1844a78eb4a7754cee91d965dfa3cb88acdf702d60767d9f5adab,0x52048101f98ad70b39078706a26a9225e8ffaf90a0bc68a08000057cfe0297c6c7e9a9fb4fc47290c58dd3456b9c86af07c067f3a946a564ffc84268d7cf5111,0x362e32f9171b50001b672afa32b0cc8a0a42be508ed2d00269d63b184642b41ae2eff6dceeb542c89e3904d0fc5cd2d810673189807f79fa16b9afa63f6111e3,0xfcf71c891322bbdddd17a7010c34ecf2ca2ab2539ffd19bc89af05200673c2f2d7664a3044bc434150904304821041915aa40542410c120841064653e85d2307,0x18a1471c115f3aa4d49a9656ca120d20d296c128481184408860c83e4f9287c800b2306ef7d1e36a51855f46709e6912d513dde04744cb16c9ae6f7c2417e8a,0xdaec7e2b14e81b7dbbca0d418c598a993eb5d8a19aa368abe51380cb1301ef29bcdc68f944372aad69182750d294911506b0f8905c17680b4431aad959e14d65,0xc37c89c57cf05da50e80ec3d28141eb65b1d00b8d7c2fb960a588bf7337176563332d999aff4ab9af027946effea22d238ecf7fa88e6df9e68738de11120c3c2,0x8693e70bf385e007dd8e09eb04821ab65afb2d8d7a55b5ca22d238f001ad4a8ed75be97e2be2d0b633452ae171725b28b292529172528b93dcb66d624f138c4b,0x16392503b206b3c8fc7a3fe44797e7d28350658988fc6baffe7f0508609042082212173a22a8e4e82a0a02420820a81d7eb0fd668e5000560cf9ed3e7cb113f4,0xedfa4ff28ca0d419e4ca231d14d327009bf8f3da6e29be88fc068efe3e300321359e47e3d1ff237ca8308506a0d7c14ef1c02b5c80d2ca4028d22e40283917ff,0x5c87f6a79fded7b56cced7d6c0183e3798e728b1862876b545955ae314a6ff07ea6cbc329b404db9acf23f1e8ff91bee6df7371f09195f8657d8fc562a332adf,0x673bdf82e7f86ffff44b8eeeaacd35619992e73f2ff6c7fcbfd2787e435f9f0004949ba503d4ca20447c658b64d97edd2d8d22ec9295d154cf426f67d53e1c71,0x796b51f484711bfe90b9fe9270656074ea99e75587e21a75567291a21be19294caf4050a9facab60e7289b469f0e237fd2173fd24e1890132ad8194aaa003b14,0x6c5eafdd653e3d57f0ac37b77f0ded000da7c1cfe166f073f83baa54b9fc0d905ed466a25fc35c13a54d2256938e7aedafab63affe7d90439c20581f3c5a004f,0x7b7f7b611cc15c97fa5afb1fec17df1f07b1705ed46a28d8ddd6e063ea614cb062747e7a61cde99eafa605c288af57d37d8c0ce78ff9fabca57fac13d5eafdfa,0x2af9f3057d3e118e85f6abbc9e033e8703e7e0780207d6ee5e3f8f867073deb7f1d79687a3e7b9f2a3de87f4bbac7039f859b8fe3f2a4a7a6f4de1eec2e0281e,0x647a622159f02e00f82e4d8bc14de378de045907c05f1fc7e3302b4404b978715c972508c7c1cc528e0e2e226ececdb52a446a20a58ebd57fc2f54a2e432e4b9,0x8c4e42f51fda0c0acf9595ea9f2b2bd5fbbfacaf57591b4de818483c7dcf5db82c5782e3f59a284840219cd2ed8ca128128282182408820c80941410c1204410,0xc4bf3e78b4009ebf1f65839ebcd1e928dbb82071450942e0af5c6248ea29ef9bd387b373607c1e62d0f476f379beb1c9c3dbf7cededfbe541ed86f9507b6ca85,0x8ca530a2c370544e851fab5285e9cc966a1863251a4029af526b37684cc71b3abe98f778531e76016acf18b3f12ef5d1005083e7ce84997d8785979ed0dd919,0xc0943408c21041501286811842082a2d8e5c0195037f29cd663aae0f9e39f1e94aacb51177f4fea4d2b9648627088aebd70729470ba24db211bf63f66d87a7eb,0x38bcd723fd7ed6fdac0bb2bd48975eb4a06e3f01d42281c059199699e3f1d212b0c1e2ee7de3b81f8565a65906079ab4fe2e062efc2f55eae27c1ccff6cae47,0xf731de7d02a0a84811042182a18e3a4e4f685f567b0a59d3305ea0a8880982420820c87a63a8163fa8c75e037757fa27c21437281b80d3a3a47f367c0b7c9bb,0xc6b16f9c616cde160a58df29f7a3e280b04a0a08408820c8280b04a0a08408820c83180a0b04a0a08408820c8318170582508c220c150318c18c656c38a2c78a,0x1cfe9cfc8f37537592f9f67a92c03d8b91242b7fc46385ff8b443e16a08797257a5eec4c9f2499b3f6a1b541bcff4de789a366cde511a24c190bd364c495d364,0x8b062382df413cc1d002d419f2ff21aade689e144f406f7f8efe4daae7dde82792283d4e7e09d7972e7c6cb99abcbe1b36fe209ce897a98efe34446a469d8c26,0x4265dbebfe39efc572fc]], by decide +kernel⟩
private theorem c66 : okE ⟨9,0,false,3⟩ q15 := ⟨12, [[0x2be083bd3b3c1c848f3c52f06cb26c3ed3f31b2fcebb288eed3d223bb49c7cc01c0a31751cefe97a8a4d4ea7dd4ea75856623c6bcd1af4471e0ccec349968783,0x105408a1202608820a8b0fb2292951c5729b7f818905940916cd6582aae255cd753c1fc1f807b2d0696247588cc2a5a5eb35fcdf7710fca923b887a897710f51,0xffb917cdaf96c79aeb352b90942404c1208430641fa729afb38ad66ccb8d6876625a1684941331228abf4582d08ea41def9e215132f25a72eb4ca44509013044,0x76032af45e8937910a58e00c14901729206cad06b0c0bec835852cbeb582b3832105854673a13b030babfec675df4dc359de94b534ef4a5a7c24eafc23d1da60,0x6522a697cd58baf80ccd0d26f26ccf5b00bface17cd33638ea253921b0b4a21112516928fd5811564fd17ac96453e62c8d83007e04ecf6ca84ec8f5a351437eb,0xfc1fe1144e63f7f082cddb30a06fcf837c62fc5945c96180d17abe30b8032d324144994b59e8a34681dd21da84fe0853ed5f69e43c1e5240a6b51144555abb2b,0x60b7a7ad815806538d29016c06bc98510177234138a7ba63456e32c520c432be310caf8c43e155b0aa94f5f0c86b29cd8b7e9ae851c9e020261d9e03ba261502,0xfa7ff4e3821dd093dd71d08205f83c79efb2c2f9f17aef36b06c7735f860ec0577cc77805a238ade9e31f28b5c1513ab15ce66fef3bceaaff04d7d0d57f4e852,0x20dc3c4736e8d3ae491ba92375246ed23fa58f83f87cf2794959e7c5756fb1f2b3ce0226533ac0c091821193e7983f9e289c87e9cf221521e9443ff4ab3da7f,0xe91dfd185fad6c2f31449635f0186a9dbf9f0be1e4e09b05e6ebc05013108210c151cd7bd79197b51bec462b31867fbb2d3392293d06e8cdcc48d3839a179ac2,0x1a5e596d09fd2624eff65f471ab4fe0c03536a16a18da85a944b045a860148476e955b90c561c90855a9a5a15e39b39639bd1e8114fd78398832116aa3bb2401,0x6008c26d1797461bf4e739c2df59a54a821f92432c312015ca6d5010382a0c3f367006ef987e6ce00df00007e760966bfa36faff93e29382704e09035a07de2f,0x16b429671e8dba4704695c118e768e76c6e27c074fdfa22a7c9d3f7e1802561d96fe4f9acf818003c410b6f810d067db4b8233e527c688e6fdb20ad78e15af1c,0x408831041102ee7aed8bc16e78582c2eb54f103c22c19f3de0a8ea94782dcf1a0bb5cf21384ff83a042b03fb39e45042d1946be1687a3fb35848098441822054,0x91128641c14089d825a9a5bd92a514541de33314317cff4317cfe5ddb8062831782c8437485b2840b6346a13eb86e8ea82bad6f05d9e2e4fda8c504d3f9a73c2,0xd6450343b3e47ad4d0d05909b2420ef04d1a97f622827d84ac2561d207e371d54c616105c38902203fb39e2d1946be78f41a7efb0d29373f09eb4a84a2850c88,0xe8cabd998923a06068c67beefbb0eaef42da794104268a0b0281188410820c8a039251de66ccd99a91c81bb1a8030e9800d71fa6112da900449f84fbd781cb3a,0x9a3df2205a30db297c423178d08ce49d76ba390310e40c4ffe17c71c7e200e4910a80eae9c875f0c0361d6656617c2a3fb5602a7beedfe4003627c0e284f1bf9,0xa616424cbede8251737c254b60b0a2828ab3ee801a6a9cdc871b3c035e8165303665994b7488a76dc5c45192f36761a933587fa66b0c1b4cd611a631e9cd798c,0xc494947a3118c744f4324c914f127d4004c98d8db0fda03c2a697f5f3d59954859cdc8d0049209b57aabc6d5eaaf2a49432cb5478e36444dc45cda3cfccd7fcb,0x5c07f9efe03d990bab059526bc9a0932fdf70b8cf0437346712e4d7c2d0f2786a8d6641179b18b89712532e172fc0fc66448640231cea8281d31ac7f436791ed,0xeec8bdf252c8432cf0b3b18425e19e44bcb192ce81eca8e6857a78544f844d5cd335033b481d4750c6bd1c07142280e284549b017cd2d289296d0067e651501c,0x408820a892da8db4d48d6a6791caad435090230482104190063f8ff8b10d984d3835f39ec3545452dd8e7e1fce7aa5a0ce05707df9fe784a0a04608860a8c42b,0xd84d46685c1c6ad61cd63925ff6229cbd4801b9ebafe723f167d4500a9b32d33076e688957d9f0b86e01be83814ed76b011ebf9d0ca55f0fd94fb134a08a0a04,0x6b18589f7bbcccde564cde5613105e561310b84c0a84611060a81898898a5d521569200ddce7f11ca0009414088210c151c99faca77a17bf9de0103a7e30010,0x903e81617fc5f242ffc4453b02f08797257a5f0a4ca8fc9f9f6e4cb9b5f81ab6d6ad02c70045c030c1a5ce0558dcbb679705c94a3face55e25675830dd471996,0x6b89f0b89712e25eed1ec7d13cf9ef1ca63803753b1cf109f2ec03bf337e97c36673c73c464dd32f432748bd43e7b1d8accacc1adc76c76d53cfb3fbb900a1de,0x65a276f1acbc11d81ed405c9490283eb6407b1f464e8f754e556a07004ec10ca55b1382]], by decide +kernel⟩
private theorem c67 : okE ⟨9,0,true,0⟩ [initEqs ⟨9,0,true,0⟩] := ⟨5, [[0xdcc010ecc98524626b7269ac401a71a596bf48d6b5873cde01517b85ebcb632191350c89a22403541e6d5066950669cf094ee688508016799b3e009d79800003,0xe688cd1d7016fe31e57685e00b3cfeffa149d69affcb49a3f68a340841e8ad8f762800b1cfdfecdff789e576ed01ee0786d7ff7f55aff79c06acd88ea705bb50,0x61ba1409d79c877626d7fc69f8c193ce6cd3f0272260d4245dc2f027527f73537fef0bc9db58a02cf27ae727f1792fbbf0efb6120089134015a9cd0b8c5290d1,0x4e5ce840c070003060e5286b28ad5be97fa7e5e82f250060343f1fd35694ba84a27d8cc66d1f7829fe791b426aa4800473a3eed937a0171236d74bb429021c0,0xfe9e4602752742060380006317cbfed64c43f191a75c00078e840c070000c721cd9b409d798d0be1b8933446fa93000303a10301c000c18be23ef6c33fa7990e,0xa1ab70abd135c022c18d6040276468ba400008e508bd1b7de7f0bda52af96be103a89224c529302771351d6c3e3fa6a95fc52813ad315de781f9f3c47ff3bd9e,0xea86dae2f8800053fb1235f4225c9c9894a2e314ae7ff07190345683fc144865a48f764433874ac31e23cb6001a8e17b80000b1e2198800053d6a397fd359df9,0xefe617a34cb4cb634b6b48016d3feeed57d8feb1e1be02e400041fd9aebdc15737604c0005cebfa0eef1eeed1373bf83fb4a5dcc00058d2c291219ab60b7c201,0x9aa8bc10877cb9aebc8af3760bccabfc1d180fbbc785f211bcc761378d]], by decide +kernel⟩
private theorem c68 : okE ⟨9,0,true,1⟩ [initEqs ⟨9,0,true,1⟩] := ⟨5, [[0x65e4d68e4d6ebcbe10107934b9a545c2b4fab4fa779eafaa1eef15abc018a7209bb9804fc9aeb7fa88dffe95eaf7b047016b85a0434400000c01b4989002cf3,0x5b94bf8e090a4f14a800001df7feabd57c9940eb96dd41983251d552e920420f456c7802d53707f66ffbc7f2ed804d03c36bf00762842348907d51b5800091ff,0xd801a3980369321272539b7269bb49bff1a7e3065a0803873bef8897d8036f3bef3537fef0bc9dbd0276c7ae7226dcd0628ef94b75a11200060ecf18a521a3cd,0xa9a61833f801c099115d8860aeb4015b9f9f5483cd2f215135baf2510a813e898659e52ea1289d73c8a3bd52ee93fd9ca4ff0002e747b79bfe3fa09b4cdb5d2d,0x4be7e367857002c9317cbfe0abf1c87e323579a3802b13c4573b0679eec00b24c01b49eb0cc41c340497099a23404af200a7cf6c2840c51f3c015b98bfa14937,0xaa3475cd552528d6e75c5293016793fbd4cc782a1819477b15c474811c162582f07ea800248c9b52449bb6d790228277dcbb0702e327bca377f9dc33f801b79c,0x3712184df047bb298df7767d5e572b480087385ee01400ae4e1786077c01651b2fa8e5ff4d677e6b36356e157a26b812be31af196440b3e9e5e01faa00b34d10,0xf61a37a5bf7626ee617c1f8479522dd6ff7b2dd2dde811163f47c74b18980b3b9bb060bcaa070058e7f7883342f359bc71b46cdffa0a9b30148a1ebf4b41fe0b,0x10c1918a0d82af3a958b570339052b16ae067064408b4ac1182505033048210c1d14ac000866a2f34dde663b825526b052552696c00919cd289fe9e42ac41a8f,0x9c7fb9aa5de3e7933e11129736a817f952cdb41094bc6974279fcda9ca89b66af6e8d8f9d815090430881]], by decide +kernel⟩
private theorem c69 : okE ⟨9,0,true,2⟩ [initEqs ⟨9,0,true,2⟩] := ⟨5, [[0x9aec17935a3935baf252e2009a4d2ebf2e36cbfe73d6f41734699531f61e6fbddbf5dd9a3a9b750c0e11230011339afe547c20cfb07d2006d2601b40d1003473,0xf77dffaf97a6b8261045eeed96f826d6c1916eb60c8d698b85035da4e003e4dc1fd9bfef1fce7cd008393c36bffbfaad7fbce0506acd88ea705bb50dcc005d8c,0x58c1df1efbb4f756cdff1a615353c9314a09b98c4a55fef7f8d34e4a54b626da11c2f777c51dd2e4a4b0274b0271800d01d9e314a4388156f3c52a006d278d09,0xea1289c9b198cbf61f7829fe7904d54900600760ade6ff8fe82c7336d74bb403179806d03210305e43d390c226f04d02a9e4d3f1832d0403771e25de225f601b,0x33446809260062e70bd1b6d0818a20e00cbcc5fd0a49804f82bdb0cfe00dd076feac2bb10c15c00cbcf1a13cfaa41e6864d75e42a26b75e4a3ac1dcc98659e52,0x7189ef21429b854effcee19fc01b58e25f3f1b3de78034131785fc33fd25221bf1c87e323579c401949e22b9d833cfb401a09806d03d6181988297e6f37f52e1,0x418cb8d144c8f3a00f1caa4705cf94a5141294980f451fdea663c1534f5718e54aaa60b84a104a92dc454196d71f2dc00094c9b52449bb6c9800309df72ec1c1,0x47cbdddbf76531be167cc72800b4cd2dfe37401989c2f8cc95400d08c29a289472ffa6b3bf359b0be96e157a26b801de3fd5e0cd409f54d532bd2f8034531215,0x137730be0fc23da1202611022182a05badfef65bbd0006c7e8f8e963027cf3760c1795400cfcc2fde20cd0bcd66f1c6d1b37fe82a6cc07aac625e9683fde26e2,0x10c1901302a1204610860c8f4b1f1b52b0c09052b25bd9b1033d2b00d1822802dc31a1ac1a61a5b34c26cb634b600c34e6944cf32a86ca0351fecda21bd2dfbb,0x4e3897de23ffbc14aa852839726afbe275c5d9d72f35e07bf4d2e84f3ecfa72a26d9abdbeec29b03eb598260542404c2]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c70 : okE ⟨9,0,true,3⟩ [initEqs ⟨9,0,true,3⟩] := ⟨6, [[0xcbc9a8c4d6ebc94a00044d2cb5f5fa56b0e71e6f00a9871f196acb72dcb48b70c8644d96e43226889003c879b5419a82ca50399e7d200da062e028c8f58062f3,0x5ff981e7ea5419833e0a3abae4cb46c7b47aad270025c6e09e737fde27973e6804589e1a131fb5e371d21fddf77dd89a0c4f544d5a7bb7aa26ad226802983fe0,0x82ca534fc0fbb1894abfdecf269a720c197cc3edf7e8a30bf52d94d6b48cb4b49d524070822800703b3c62948710536c78a5401b40f8bf3d57dcbbbeffd7cbd3,0x20c59b6ba58097d317014647e0305ed36643d390c206a26f0435511a69e4d3f183279b4051e1df72ef1122ec0512183db9eddf7afbce69feecd3fea9ff82ca5,0xc57fd585762182b8033e9dbd09e7bb03cd4e26baf215135baf251d613f6cfc7f4d5a52ea1289eec4db7bbbec47d1df28ef9b929238054dc9800189d824dd5e7d,0x1abce201a2cf115d88679e018a4ed014646420aa171a174bff791bbea5c26688d0124c01994f5fa0615b420628838067d317c4793381b3054f23064f202928fe,0x9737a77bec3bcbdd5a65b005e87a922bc803493bee5d83845453d76e8d4b0aa6f371e5fcef67bf805121c4b4259e0700c5262fbc88f0cff78292910df8e43f19,0xbd2dc2af44d70098c7fabc32c1dce9e015e34018b4d159e0c0c142121e56479d0078e552382e7ca528a094a4c0cca8fee36cbc782a69ec1618827d5c14e4fa77,0xbcd0bcd3b6368d9bff4153660511e312f4fea57f789ba2184d23207776fdd940aa98c728018e8d2dfc030c9a5c66288062a3c6c509128e5ff4d677e6b360ea9,0x1f40f5ccc1eb4fa01a58fd17901684351fe947a21bd2dfbbc44ddcc2f83f08f68480984408860a816eb7fbd96ef401cf9fa3e3a583b973b3c2ea20189cc2fdfa,0x1212120bf68bd28406a2eff1eec179956f6d17f23279b4103f1ff14a0e528390fd448393038ca226c5676d138f4714]], by decide +kernel⟩
private theorem c71 : okE ⟨9,1,false,0⟩ (q16.take 1) := ⟨12, [[0x37bdb1731de85ce85dec19742e1e4784ebf246f77d73e0e172317051e4964f1d51ed351dd2d230c82a3e02e35e3796a7fa2478b29e30a246a384d8d1090b1a83,0x3417541fa7d897dbd0c0f2a36380a08611022082a3d3fc8cdf4bdd7f6ff75642cc58cd7d368eb105cfc38538f8178305c5e76fcbab7175a67a18428769b21819,0xbab4babe166f4a9198e78efc08de4cc17f0e2a4354c35fb1c4ec797163e8b686800943408c22084106404a1a0461104208320250d02308821041918f5b35f6ca,0xd8f06a70318e3af150bc501cb932478b31c30a97fc46b23d7c7fb70c237e15444c8a6eec880616bd87a9d6f625f6ad205f66aa54acb9a9c12fb5d1f5f813b13f,0x69b26d6b1de851475cf0a557b4ad29560b2233b673e71a1a27a558c83fbef9f00871521909ec4ba9f496d797713e4ed5f271fe4f79be706f17f97cdf9638387c,0x83b49e0535ff60cbb8bc18f09dc5e636d7ea10581410c220841064637140510ba2940510ba2943fe2c51437745df8524b24ac92b2ac16446637cd4f827c34c03,0xdb9d13ae236480cbb1c4e8721c556b7f0235667d1ebae0054ccae642afe5732b296c5faa9981e911cbb70b67aeb057daac2d1dddf68dda185546f04779418db7,0x6b12cb547804e0f3d555eaaa757e3cc6776c4b80171c568600000e3f1bfb676a9bbe036fdd856edb57f839fe4ebf6a442afc502f9d912796817ae15a1b2a0712,0xbeca7f7bb74c0b04a1182420860c8c47eb27f21ab2e60ee10ae00981140a0a9e019587b5485c4297721022427c81af639e48ac809e41e2596a0c4b02377c5d52,0x685030b21346192486a81304809844182a09ed0276cca53b098350902308830644efa5dd0bc4e98c9bef84c228281182420860e8b64ce04dcc6ff04fac0e2436,0xefe2d7c9c78d34512dbf8b3da7830f5643286443e72dd6510dbf031bc906a998130d88ec260903208410547aaf3eb8702dd31a3efe2e23819ef312b7070c1add,0xf07a61542070deec62ab5bff41e2e066d332b9cbf959e7021ab9e7ea8408d572e4e27ce48fa7257a800ad4b8ae56c0eb0d30e546880758fbda91631f7280d108,0x3cf567d425dcf93a0dfa0378fcf3bcd81a613b576c9d4e1a545a488dd940ba7a2417a5028c611f6890943408c4204410640e3af8e558f98ee85e114e0240cf79,0x20a8cd5352623b094508a05ed5daa4d0360db5573ae7fef5098240c82104151d73d734ac29b5573ae79564470449473558e326450bc9de6f1f9e9cef28e11e3b,0xea3cd8885b3c5d504a57aaf57edeae13cd63870f76bbdb9df48522845d555d9dbbbf0589d2b9d800ade9a84bb51ca9d9720cc19894a03f42637094d2e388c613,0x878af9c696882cbb7d7ddbd51c4e06a3ad475244db881aedda0830b5b43449d8a88298e6f1163c49fb4cb1d997aa3a8dcff9fa46d2f0dc7531c44db8b1a2b3c2,0xfd3270a4508baaae75cffd0360cb9f6aed5267a098240cc2104151d73d72819ca2e7dabb56559200224a3a733b1be7edb88c79be2999abd94708f1faa94e4178,0x5ee66f4437adb340d429d9a68cf296818335fb1c4e0674129ddb6aad52d7633b5446838d116b9506cbe19d04bedc078bb4f82c5dcffe1c23c6bb6bb7fcfc0ec3,0xde379ca763c49378de9d8a83306624eed6d0ecd0350faf19eb1fd18f88ea59bab1dca7b573c8067f6d1dd2a8ee95161b04a0a04611020c8d7e9fdb7a7f88e603,0x83c4ca65832b7d6bf34859eb1c1208c1f9bfc91cd6dc2d9724395363ec3668365f670f12cc406d02f00a0dcc1bc0dc1937a248bc44a1b4cc75a462a7787124,0x288609042082a078aaad9f5fb66d9bfb647debfebf7e1e194feede6ab2e5c9723e2e47c1f5bc99fe116be758a2d0a8695053f3d9a3e468f2ddc60553de45831b,0xbf27918118b1a31184f35e3d3a444f079259e13bffdb8661031544cc1f47b4d00211522cef720a108a917e71ba512e1434550aa2ae35204b92e0a02e8931e7a1,0xfb000bdbd502a1639075e978c6ee7efce038fa310f8b6af63e5ec7ce4d01ed017d62fc2afcce1708e3c420e01bd1f373dede8f86031ef6bd87d68fbf3c8273ba,0xa3a45e594419f2906c0981509043048106404c0a84821824083233ac27f09fc27fa1f38309fd892df2dfb6705c503005754c6084707e93c1e4785f9763c29ae9,0x43152ac55b99575f8de92575fad49778e30639c154d5933e3aaee46ca351dca55f000e28e31b3007e0b40c1bd13c743ebdaf68bcbbd8d1377344d63d8ddcd0f6,0xbddda389c0f5810371f01bb1025556ca1c408796ca1a3db2e448280fd99e00edf34c22ee3923f3a49ac45ab8185b3db5c438e6dffc497901b23273b972aca1f6,0xd1c8d07cf067b638af4fe5e1305e0bb558d53976db9d72b62341e6b896c3c34781c533451da93a7a3489e1a441cae10acca7fcfe33233a14e9251fa312a80390,0x2099e4b0504e8e23f5860f096b668987878378de378de37bc1bd0d8522037ef6cd891b44cbe49f3927ce4db3b13d6d7f79c4f4ec151102204410544e03e7e3e7,0xbc47324f6a71d636123c74b1ce4ade264be72a0c225392913bb3cc92a0c1660adf9df9427c508e6c6dadcd1b6f0e0948a1d3efbb98b5b344d33f11c71dcde459,0x61085b3c8e4adc73d07ceeb86166a3c1bd47ae7938565e4e7a7e0903308821041508c9ce9f8067a0f37f6adadd43d1a6ac99e3ac1f13fc508]], by decide +kernel⟩
private theorem c72 : okE ⟨9,1,false,0⟩ (q17.take 1) := ⟨10, [[0x786278560aceee04eeb2f6b4704a1a04610820a81c78234e38ec211c195960b3e2a3f90c16326edaac49de330d1d7ab01f32cdf809e51d96d4c40c207e9690e3,0xa25f859907e8f3e0d2db543a07e26ba3b3235b47c1cc05120ddaf83317eb3409e818a0db85e025e740bc23b26b0a20478c65dd7dab87040a8880984408820c82,0xcee30a07cee30a07f26d9b66fe3be801eb03c5700d40a08609042082a2de3904da743a5351820b4ae66a5d944e634504f423fd652156e7f233bf676cdecede99,0x2857ba511d4c6aabd8cb73e7780000705757d820e8d5ee08d4cfb043cc1cc6405010e508d67c3072bb1d0d6dcd6bc15191ae09e0544404c2204410640d3b86f5,0x518d9365dae313dfa2d6b051559aa813e63891bb6d304896b4e216ddcfd31eff0b35686f2731193e721c556208d4725c612bc88342111d9795bdb0128792b901,0x14364db64c90225f9255c2139016002c1874c32b2da652202eeffd00204e7662518414b3c17513794364d976b9427ba174c8a3d6aa4bfbc04f80c3224ec64b21,0xc46d98eb7539b69198d1de77668cef13b32dcb704a74346d9612f8e12691b5a085bf13c59947ff538db36cdffafb46ec0bd7c1b8656318738fa35486bacae726,0x41b35ff25ed67bb0df900e4089b8c438e11c7f37df45c4431ace404f20ffeb5f00af194aa21dbcfd7752a0cbe6d5381b5bd33dd4ba68af7afbeb8f172039f071,0xe7b2289c0fe15da682df624cf274b867fa67fafd99fea31838ec866bba86a058b98c0fdd752923e843e4ba813de83c342da0f3cb13c9452334eab4ed2befaa52,0xe24bc24ba2445050131081104191202282611022082a01abf9cabeb57277a68edd6debf5008fa8047d4350ec5750177bec564a2ef62f6ea0f62e1776c71471b2,0x46d58cd5e70ac48156739db21db0d12f611fc409f7448e520400f8c4f1467a8e8bb81a4765a8dd3fa796a293777294b13626c4da04f44f11dc0656d86897b08f,0xea762bbc5a631f88ca83d3f67585aab57b596afa7256ab37a337350beffff095863f59ff8e4647326c8eb716f00604f20fc232c32f8be4de4df0567b78c0e8d7,0xedf1e43b345dc83d37c42feca40286c9364d1db39c522d013e636642e4acd9b1cf8a614c18e287520e83de6302884754a5e23f3afa31f3aa4892facea85b1df4,0xaee911815050230415005154c238be03b1508e11c23dba25ef1c08faf744a460846a53956de796255289c078935bbd010ed0bd01c54187c023c63b5a19e43821,0xb4b031a5b08e30e411c721c872cb1c93e7d5a3927cfa7ba0344db820f53686dc72383ca2fdae0b04a2202610820c8aec5de53f94fab829ef6c4b19fc67e52c4e,0x2c3eac18985eec607bbc47da24596b1dab56c66b3ebd1f58bebd83e432eebc076badeb2932c4977c6ac872d94ac5d18a6875ba3ed5f08e3c318ffc732c735db8,0x12dd8e7e7952b3e83508c2204110921886125aa30e3ed02892601b9367fb43fe1827238c09e4197a3a8632e4bceb8b1f3aa463be9d98efa0b382d320d107368c,0xc15936cbbfe912b108160a3ff46a1da2a3e4867d0a48fa460906a614c3bba4ed6aeea07718c0a201d35603cbe97f97d14fb356a1a84811844082a12230496eb4,0x8798e3422e9f27c42adcf615f5ebe99bd7d7ab324bf232b0fd1e763ffd4603a07d26bcdb3064947da240a241a5df0963cf009e81dad0c67d5184afba7d0aa614,0x78caac17d02a220460904208321f40a8881182410820c8cebd24c84708e18b8ea05ba243b289bccf33cde8e34315b023e936913a860c08e30fb448e405124c1d,0x5059ae9a2200b3708e92d1141404c22041502e4f7a4c730eae505415f429259248602693e1a3957591954895c0230b73128c166959d73aa2e886b8b6d9327bd0,0x32bcb7a323d788cf1f9e97f8e3421470308836c18e4d76ea25f7e9022f32f3b86343ea30d7f7afeeafb5f72d94378d89599a1a4a7b12130482182408860c8991,0x5ee49cb7a8ade8e087743975ff07d]], by decide +kernel⟩
private theorem c73 : okE ⟨9,1,false,0⟩ (q18.take 1) := ⟨12, [[0x2ecef14ac0eb7b14ac433b976d884310840b061f03a03bd5c2797719742bc599fd9a99bd9dfacda9a776cc8265498d5121c72f7f495669165b338e7e7e969283,0x10544dfc3c68b96ef8deb9daaef6dd2230480982410820c8029646fb4ecde37ad04a5260a044e3910e0a4cc9830f09bc23683cb3930a4d5b2cdb013c63181e77,0xc5c9d204f08c2cedd327615fa1f3d7aacbbb2bd5bef83cb537673fc5bbfb6adc74151101308810541bd8daa37b2b6563786c1184408220dfe9f9bc161141408c,0xa1e47b2d663b51a18bade830a3a868e3ae07a37bd7e85b216c37b5f0c7038bb4604edcecb6b8ee11d6cc9cde3e6105845050230415196c340785ded2bfe928aa,0xcdaa37a27b3b7a76127abf88584059dcdf976c31cf8ea16766f183c6f0ecee24e3691af55b5acf80517cdf813cc9b82705c1edfc725f1f18726c75fe5db2dd8c,0xc5e6a0b7eb37d541b418050acf86feca6f9e61886f0ed52939b566b6aae75ce230480902088d0f0295a63a3af5ea15c4d52d0786cbb5b5a7a360f81f93530a9,0xc80b5d067000119cea34b9f5c4d0a223c9cde51dded2b58eef8d9709ec0fd91fa04ed8ff9f651a38ef3b82ed85a3889a3fdf63d424f74a117231d40ed6c27177,0xd1acf1bc14a0b0baf5c0e0a0bbfb654a2d3ac0a1a1ca927bc269d712f9b07ad187606f31c6ef379d76dcc20ffbf8bdd831d89cf85b7544ea4389f2de4d77f15,0xf3d1495e3f1802af9f1861d3b0cc7a3b1e8ec72f9e06fcb8480b18b189c50a58ee27cd7953400a727274ce9bc2b92e2a09d80cf9dd946943cbf4ef09447cf518,0x5023088110419045b5169633b0ced4ae30c8501bb65d6bfa17cf03b7ef9f30c377e6a6a03b30f8c19e2ef63e30678bbd8f9ddf24a4139ef2f0e8c13a173a173,0xf12ab2d8c16467042bd94de99fa67f0c5933c2a1299332664c50854ea11cdaf3680a5698e8ebd87e06fd200b41e1a8b4f6b4f47f651a58c5db6df82ba1f1f045,0xad67045a500d131c802419cb34802e5aac21198195e0fedc138246ff170a27421183c32b91cfc108cec673e763101d8f7ecbba7e1e4e4eacdd6b91c5dc35c137,0x72bb5da2bcad82adeb1de6028307e813c334d7941446bf6e3c8775a9afff9f28e574327ca87e2364595df943df44fb036f5c0de748c462666430ca943f13f5df,0xb3941e8e2b3f61333e82d59f1abe208ef9e4a2392a07eb033d264f758c5e43867bf97496ef6e9959741869b2a1bad463d8f633fd8a8651972a32e555daed158b,0x94dba6e162eaae8b6540e29bba1e87a1fb0b66a765eb9e0b5acefba2595e449999a5eb898c7703a63ff61a0cc19fec3419882e0a0676cfc4f2ddbb3abeceb3bd,0x653c5481453ec5205372c47deec4716338ce22c1740b82981119c92debbb576a7aeed4695d95b54b60b5acfd00a09359e5fe0868f1c15a8a9bdaacb9491bed4,0xd3690df7840b0302d0c76f36de6df2a13fe08088ce4d0cfa9db42f19767043954e10786208c945c9c6005c7ccd97b0406877c3971be00fa04c12866110421832,0xb77dc9b52c2d538ba077ccba6869c620142edc6ae54531c35629b640aed1bbcad6dc9fa9ca95fb9d54eaba3a2caec0ac498348ea2d9efeed6fdd7285d5938d8f,0x7ddca6eff0cf1abeb59be5cd783de030276c69b789aaa67e32cbb80ddeef05a62702d3038401ca1c2b62900f07ecd8cdbce3bc8db0d3c4036eccedde16fb936c,0xa9637a3e85abb1eb24f9c89eb4d9c4fb30dd92e686ad71ad75b7a9a76b94cb8d1322147ea574ee4b9c0a7418d2b852ccddf56e356b58ebe69c9b67bb03e7466,0x6aad55072472b16ad520504e3d06fd993f48e64c0e1603a5e49de481e971d81bc9753687eab9fa5e9dd28f70acb007a021b40c75fc1c3d4fa42e9638cba9a950,0x1fe32ebad7f813b631c51ff1cb7fcfa4f758fd8ce00ef19c35dce7fede59d5f4310e757d4e675a603108dfe140ce719afda4e244cb16c1ff3797ba94cfa77a7d,0x12c0b471a3513ddc3c5692791278556123e853359f2eb9030c77c486698e28ffba15f63f9f49eeb1fbe0df8a68fa95f7d0ccd133fc642c300c031d866f5f5393,0x65243aa6a319e6a04ed8d6aad502e49a90016660f3f9cf85247d3b4ad563c4b4951d08320be8b9131f4333763d1aa21ce7b5c5739ed749102905955f2b5f35c9,0xf51844abde28c317d19f757ded7b2d651d8a67b47616cbe42c528cc4a30147e75ceac7d7d1bf08e2d06cca1d81c942426abcd14ab6fae5faa5faa5f033ed7d4e,0xe4bac7c0517cde813cc9b43c9363d08ef37ed8c153e97cbe85d23e887149abe2e50ad8ec4aa24c1c526e75a4925c4d9b744b89177b2cb25177b08e90c70e55ff,0x3b428d1c8e7a21ddbaff9afda09250fc0e4e4954109f105181d549ebebd5444bd6fd27b6c059dcde9c604a559292df4757bba75475f492724a1811]], by decide +kernel⟩
private theorem c74 : okE ⟨9,1,false,0⟩ (q19.take 1) := ⟨15, [[0x1cb4286fd81db05e21bffcaf686af56072e465991f6cc477e53ddf261820b1372b40ad51fdce59b206b3b12bfbf00af31eb3817862424c28984307107193dd23,0xed469abbc778ef1a656165aab576e76160bc4204b9ff1a1ab9efd680a029bff111aae276e0fe0978f2dc1b0d18e53b0e476836391d987c3bcc5bbbcedf4ce54a,0x35d7f3bbc71438af4e39fd2b330870cc8efa180f0e49f9353923c9ca721e013b23ed63bc88715824e440056759c38db0e39b5c724dd8d2cb506171e1cf02c6a0,0x7f053271635c7929df89ddb3b9f01c3abca8b92bdd177e86a4fac5f48d68ccec0a8482184410860c869ffe3d7ffe2fc12708678f470909d073b7b679221e3668,0x70dc01bb1c3b088281a38fef0da3b1a281b77e18779d8609c8f300d7fb7f9dde653994e0b08a1204609022083a0cb64c058450904304811041d0573aadb0eed,0x628714d9a53be5c258d45e81465a390f7ca85b5159efd4556fb662adde577d886cae2efd069ae6c6fd845536694d8eade3a9b5154cfb43731ac31d219183e966,0x4335f5116327ed5bf4f7cbbfbe7b6ee32ff430012b756456f5bd114d193e644f9941b5fb8035eae631ef5bd44ad8381b6e3c060357d6857ec3e712e06d36206e,0x3f83f1019984f77ce60d2deed7f1c15879a73b51a973ffc9cb0f9db92ced8281184408860a805023088110c1509d45f018e937be383505023088210c191eb07d,0xe30481182418223cf5bc54eed8154936e570f19c791a82505023108305404a0a04621060a8f6214776ded88db2836840c9cbe6331a6020f03280007e301809a7,0x4880a3b41bde3e08d9cca5b782c1cb282811844182219aadfead996f5bd925ad8ed7a0905023048410c1500a04609082182a2084c638fd08c740f4519812b4f9,0xa8cb64c28aef33ec41ddd361f581d333036be71c825fc8c73d8a201ad4153b20d73ba6a88958290fabafc90aca4fe1d6ee30974865dd429752b2de95a375e880,0x21d5e52deb7e5334ee0b94aa06ca13147ef7edcacda0a9f10a9f262bb5da84096988286077aaab00ea898ebfb3bb4d36a8d35794d6d6f42e3aadfc9e9546fb43,0x786407b857e8da7786cee73ec71071bb3debbe8ebed62c6a0c0b411fda28e34bbcabea5bc19cce5cdee4cf084c1282610860a828bdf28aeee5dcbb957be280a2,0x8143634d80acc1fab7ae2acd18ee4ea6d67bc75fc9ee15bbb07bb3971790e6f6ffc920b5379d014880c3a95a8ade6b6bbd7c9b6bbf5d364c3e5fda4942071192,0x990ee2c0a529d08ff80b77bd77d9375cab02ab7ce559a10d213a49f4641304a1204619042283a0a0a058451104304811141d0daf7c60a1114422e0708cd982a5,0x316a6311023115d770580b04809882082a35b0d76f4c7ef0445a6164336f59b52d64ed78d0cb799f5f57f617850c07ad31ee0381e9bfeadf9560a6a2663ceea,0x47da267d3b4fde45c09f91adfea490d82404c22044106461ccb5f9f8675a1b04811022082a0df899ca26c813e2333f134c13d6b6bca8b922cdc0ccb196018456,0xb80d1bb6bb642a41535a120e7ea05ead8f5c89b05d500d2fa839ac23deb7b4445646ab493fb6128280984410860c820f42505013088210c190a4a94338ce415b,0x78cc67d285807840cb6b98c5b0b762a988abbf14b4c589efab66b136241c59db99f7cd23a67b5b1d34fbaa6e35a7deefb58fa4061189e2320dff58eab353a40f,0x3996c526196695dfb5dbbf4b1ed9206800ca59c171aac5d5bb15bc2a89a37e74f44bd99914586bd26cf49b2338149783441f11b707b0794c80d20c219577c88f,0x3ab480b4804c20340069f2f2f815f593493b65875f2e337dc2a5337e06082509013108110c191c24a50fc0fd0d7d6bca3211813b239c7b0ffc1f626fbdf790fc,0xdc948438c3f6d7e632ddc651ff2e1a128ac0e2fdf37c34399172e0f63cca488383c4520142a394b6b73096833d6a3e8eea2ce668227b1fb7dfbefcc864606ba9,0xba17015a8379a71ff80ffae59bed32c400b04a12044182a2d9002609424048410c19091fb11e9e340a181bab02a0a0462104218320706999a7ae673654fffedb,0x8c9ceb7a1468fcbe6c32fe2f2e04f88e25cb4b1c72f1338c41b70184d14096f5c881b04a0a0421822243eddec7dd2b8afb0007e10c76713ac6cd0ebbd80ad51,0xa418633e9461636db4413c7b1e979e94167d5e82100d2f83c13b20b809ed06347e5f1eac254ceeddd017c05ae8dfd446ddbc990cbbf1722e76bb149825eb2051,0xf8580e7c15f50bb1f39212654f830bdb0df30ce185dafe8e866dafe8e22542557d4edd70d9e54cb7e1165e623274de6f71baa653342b2f9bc7cf2721594830f4,0x547801aeb52187830f061e0c3cdae231c7cb65d9ec43b71b825e517b458ba8a6144518580e3d31700e0a7aa0ffd40bd7defeba73580e2a9900404e02513d01a0,0x130c821041d167486c86ff149e46172af086f5d80433886710ce13827014e43a00f70421862efc366c07fdcc5f26c4098c4d3f69b9f8e34ae1794205419140d,0xd03a895125a240f6c0f9400fb2d2c6caad9b547ca81e7103481857415f9d078ed3c08fdeaa0d2a3b4454769acaa6b2a1bee8f7de8f2abf3aef9bb90d0582509,0xb92ccb0c7e4b6ee50140884104110390e57c36c6d813b83a3e6e8f174a347c58cc3eb473f25b74502404841041116a7bd204ec8e2cf7cdde481cca3f4a007d40,0x8811041d0dac7d3fff050430881104150e2028a87682bb6382d1a0ddb300df0c3f4303763c13f4f312cd051927f380f88462056d64f928ca0511f092ffbf56ef,0x312b788ce626496950a06c1f8681753ad42b93d2d8677981a771d451000dcedf91959d186f29deaa514ef577a9b5ffe9f82c128282184408820e805825050430,0xd9af16ca2325e3cd3db67bbf6cf6b0174e37f231153185e85c2321ce43859cfb539eb8a6657ea3c3ceaa8084d469e03cb94a44d802f58621e2aaf7e83eb91625,0x58058c59fb702506d9bd9bb1141408c21041518c5df9bcab90a55bad077b64d62082abf9f6e79fb65c97b5ededb31dc9bda7ca57218bce9265e89e081fc3f66a,0xfe387c19f996818d125343c67699e31fa08ca1c51f9eb60a37ca85aa4d3c113341226941f40a189df7afb7d721b21a3290df5e85826bea6b626d37b8c9ecaeba,0x470fadad9e4bd02c279bfafe2de6fe39cb7451e37de12d842a8b1ad8b96d0eb66d143903178b5ca2599c243f8f245f63f14cdc05c8d1c1625de7a74cb8c2f0d3,0x434d6273d2d613fb138d891db12ee13ae21c204fed9cdebed6f36c5b241505013088610c190c2128280984410860c8500e47031afcd16ef936cdb21fcb0f085b,0x11495516f1a65]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c75 : okE ⟨9,1,false,0⟩ (q20.take 2) := ⟨19, [[0x2f02a573e8150904304810545b83e7e3c6cf0dc8429768a30989aebc8a52b4eaaccae95c754b8faffb70a4507ea0f5ad699448429768a37e8301c71501962d83,0xb0544304821041513b82edc0d009ca4c310c417e400365e3f027a76fd3b27a03620613c07060dfc5f13a0e06019e939c76144c3226dfd642c4858909b8ecae2c,0x86f52b7b1f9416c73b8ff8292052dce39e8b80ed8a9daa5b120b76075aa682709e35c17fab40bd4a6b5abf269825f7cc8e3c3818067a4db31cf9be5291a8c6b3,0x652dc9b918f1318fea884d549cd03fa9d4cb92ef8be5f1f8504f909882f195595c35fd8bff59ca7212fbe7961ba2b746ad7ce210c8dc65a438dde56a35dfcf4c,0x3b746b410eeffe41140af327af3392dbafed6a06ba30f79905112da616bc0fa5bebd89472cc5940752886d96c7bdf18d604fcdf749dfd08930f932307aa59866,0x310cca3c346347814e13c09a7af8f3127bd278db31d6c850941408c12104106470bbfcbeefdb384f0e593381f8ca4627862786cdee60d9580c70e598e9881935,0x34858e1d33eb5276ee475cd6bff890c31c89f080160d1017193457c3508f1e49d4bc8746f9d3b0c1355e697f15205eb40bc17ef28ea39660b92f9d1649ec0c89,0x860a829e9bd309bb9ba51182505043048110c1d0d1507054a27e004ff35d81360ac621bd36da00583592eede59361f3539ed87c811cbbec4bb8c1a8caa34da74,0x64bb4ddaed69aeda4fef85057deeca0748a5fcbd5385133a5029fc72c9cbcf39985ef63338a8623e0558c722718616f25861aca20af77dddf4e13f84a0a04408,0xd2e25317c818d63f77377626b897f28e24530922941f067e630edd2bf98c0d74b886ebe40c681f18a5fd869e675c6cbea1a84835d92814dd3b7d513d5a594b8d,0x3f37ca28d5aca9dd442bac990f8964d87cd4e7b2161e14c6712ee3077defbe304d7ea257b62e21e3494b4871f3ec36eec0b175fca0ba507c19fb3574aff96631,0xaff4b18fe01ccc85aa3d9a76fde03b001a897cc430717f757d2ff0b2f97c65285136695758793d574de6fe97cbe30efdf495f9c9aef2564df4eb601d8c9b19e8,0x4306466665efa5482d2232d21c65941df0989604b3c5f50bc5bbb55cd7fa58c7f00e6642d51f3b7ef00f9f8f1557ed6759768a32c5b47807d8edaaa1df76ab9,0x941404c22104307401add317095ed41baa9bbe3741509023088110c191473f4ee0f5b3802d2999a1339b7a64806992826ad04e2e0f209a3facee0541408c221,0xf8d1780c21b1cddc92b86fbcf50c2c0f15382c12848118241832243c160941408c220c1900b04a0a046182a2fe43e8a7e4a5d012821304a0a02621082183a026,0x88ee271fb77953ddce00fd28f368df4cf81ee08d607f240b3e9ba22b2992aeb210420dfcf63db13d8f6c2031343725cbc5df80a064c5de83c44ce3425080e5f2,0xdd1aa345c71501fb8fabc9705c94fc96d0562e41aefd019a04ec4c8dfdbdf815331778ef57e765f9eb2e10990c6acf26617e1f11346dccda9004ddcb11c9aad,0x354014a70edb3c3c4c19692838258f61803c95b5f7387b5b99e584298ef44828cf6401d6a9bd0c864ccb3225424d62528a52f552d05db541a41f8f7906ba148a,0xc3d3b9cb2de3d6181842ce78beae68884a2202408820a80944404811041504f86fdcbda23278c30ad1de809f6eda581292e0a9a179486e8372234ebeebcd89ef,0x1d61d6fe2096eb41f0aae144c351576d5daa09e64c1f2d9ba37589e793976fb5f9989ba97f1afa33d1085260ea93356cd45e6e2d1b14f6de3d95eae0c92a877a,0x20885e4609444048110415075d292e19e44d274c9b0151c1acdbba65c83f011d0bc4d8c9a71da60b8849a269adc9299a071a520c01c511bdbdc6d5edf41691d6,0x29796eba041fff3edd304d465e99eff9556b60b026ad058134b8f8b1a5368480386631081860e17f9063d26b758e43b81e74d49adb22c5c0d55fedc822024088,0x6c1f60d6d092ed4ca5860b80808f37a8d9f00b2040b3e103d3fd0a1712ca3830e55af6e90bfc0cd58ed171bc6085d8c5bf494f95b5e7c58639c305464788218a,0x31af112ff132a4e5ca5cbca66854a465194973b32525c8b51352946c174b3f6c175683fc3a60b2e475c1163b1c3086ddce26783c0035926f52c892697fd2f9b0,0xc5c2594f905a4c78ce05e5252dae7ca7837fa033b9fc1b2c9fe2e7006b4cb93acfa8cff34d4ec18d47b89bf89a6898526bf672f60f1efd9cbd83d167bc8163df,0xddc4143719b229321f3cb4259e209766b1c8d5546aa3e997f4afe1e5fff0877339ab5eaf741d246d395c215d40fa5f7219d6955d6b49def56916024450566cf,0xa8cd6fe69eff34cb8aefcb8ce7c87cb8ce7c87e0d2f5486b204ff64cb204ebc97bfb307d5f1707210ab41ad8408ac932167d932ceb827b5afb531eb5f4c4dd66,0x14fffacd1d9b128ebffff41d8f9acc6ba372a9a68a2cd14983d148ea17ff6f2986d574a75e5c1e771ac8502432c5b268b1b21f0467f977a3c2788a1202609020,0x92e5361e5c279707504db14fa394c9a64c53ac407b4032a78ca49e45c03bfcbc8407ae332e9bfe7ae18101ecbb6718299e307c9b9363bee38f6c5054a7685a17,0x309bc7357d269c3bc1956b5ab416eef3ab2b3e885db7c3adc82b2091e2ec482a09ddcf2888a9593ec0ba3cfe0f0289932ed12721f9b3fcd9f6127f9b88623435,0xb283506a0d407f084c2282809820a841504c608a91c9741541504eee7ece32fbd69112268b4eb0c6f2939ef86413648fe013c0197253cda538ca737296d4a44d,0x4fe0d76172d8f282095cc505ca3a07b5774117415301934d13ec0ad2a93c1a0af94d9cacad2cad654b4b2b4b3954d164cb3f75f758956bd076c012d22c04353b,0x68385f1b05452c2cd43c3458d93015c0ed6fd6913771e361d8d8772dbf6dc7f8f08f86866a310902db83fe99377683356cd5a63480f1b23e11170d68ffd5f714,0xf2aee41510c1208410541aaf2d32862686d79fe683206ff038a83b67963e51ec678cbc9afdfa6136511dae0c8ac6aa83ac83ff66bff3d2219795e6731cab194b,0x878672ac799a89566a25626055a955caba1bbdb1181903414ff1df7bef7df19e525093365336531dc606192ae55d0dded86ba06829f830f31265a064fd6dca33,0x9ba395d79c94ff4a445090130441054057503c72a7759bef952cf2ecabed6797655f669fff2ae5255c3132aea393d570151da76ba9f7d7df5f1e07c366652a8c,0x9e3783d971142404c1204150d079979ca5797d71ccefb4ebe7ce8211ea1108baa1254751d175d07a7a5cc41d0583c68d41a828fc1b7289a92d0514c788ea1794,0x4208320de1b0461082088d25436054240882104191a4a94aea298e52bb2dd1923a47f4b76bab1c14a69f83d97feb010c68c996409feebd6409edc9fc1a313ff8,0x671181308410440294a3137194e2cd29b0f1a5234a46162910c46a14886235328a143f5c79c04a1faf1c2e81998059227299cb033ce5fbb16378b0ac0a846110,0xb900e7c74cc051acad132cad7de54b2b44d951681b32118db6433f79bc5bbb16eec5de4eb73a0ae61a83537ee1181308410441450ce3535b923a4750cf89fa8,0x39f3af4b8ec001f3c9962d83d7e35ca3e533c88a12022082232ffcab86b02bce5e5527d78efacab5e461b5773ad75ca941826aea8a017b2d817a91fbb064608a,0x129486b59e10c275d79daa60d7f6a010a7e9e6681e1b1c87c49e0a4f7f93cbadfe4f657b3bdae57bd7c55fce43e870d04eb529dd1da1127a76d072ecddffc58b,0xa2e6eefbbc5c44419cc18377a6f440dda17fde54433b4fa5d2a410bb8e0bfdbfb710f660ab57f112b7fc5cd1519732956934c4034f2a99bb76fcd526c6d8d3a9,0x780c2d53bcbdd02d6e741177d054a26dae392295959301b47c49e9a1534ab87d1998a0da4f05548bfecdcf240337604355745761eac29fad83792b960dc7ee3c,0x1251fb98013e89f18f5979e5574e4a7721405bbd064608a5123e4d02c608a52423319fc8dbde6d054a261e158c33f3d277cb180e05b94f064608a5123ad53bca,0x55cab9570ddae5ed05575f83caf38cd78ec132abd0b0a99261b269493ec0864be3e83f38c11a0f950f20e1ec7868c9e8c6381448fa8762baa949092f62b6ef32,0x662822ebaf342f6f06aa6e0d2efff7aab81dd41fde544d3547f14a43bbe15958f6bd4e3d03c152c9e545a240c1e7225ce4889825090130c82104191672ae1bb5,0xf038eb4936b96fd901a900a509076752110cb0de1c555274fa7eacc8c88acdb8cb523782217]], by decide +kernel⟩
private theorem c76 : okE ⟨9,1,false,0⟩ (q21.take 2) := ⟨20, [[0xc91276323095d310660cb1df6ca12109fc70dc801ff41caa2281315d25b326487ff8142a3907cc833f9b66028f234d5fe4e89df0cc06716eb8c09d818b93dd63,0xc049054d20d747da19e4a2282611022082a07c228280988408820c89288a0984408820a8712e24a6a69fad6b0e7a385a4a0cbc88260516f9171c6862517b44d3,0x55f5312985307d43ea4410f092a51dc771dc11815048210415005380dd31c350902308410545b30c71efdf22075ec7fd631e789696e845f2f8e8408959cc779a,0x7821e087821e2210f254e95394b13d2308c0a84609020a8051067561a8881182410820c8b6b5c4eab0fc15649887fa359ab9c0aec90d8250904204410645b4b6,0x460b3252598fecfb2c7a879bbe9eedde5a645057d0cb78382d783c0707806a7d5ae8849408c465830320158f4761b04a1202621020c8b696c771dcf4a66be908,0xce4c28653fb6c51d80776bf815a002a60388cd8dbbcc5f1ef25501c902808721ff80b7f1b07981619beb9ddfcec6ab9d8ba7635aa3de7604eccdeda12304e6a7,0x54c077dcef02aae368389f55d2bb36a58e4fedf2fe1fbd24d76c71b2a7b41d0080ca9f2a7d56681a53a9e2c6f4e7f93eda93e778baf51fa399b05efb74d42e95,0x20f5a668a5b43219b0cccc4615ef8e2926781579de27dee6385a4a0c98d18c2e0fb0419bf67632560ac32565e4fae0fde623e4c29a0f7d8144b1dbed74429dc0,0x2dead1f6891c685ffd1ceed909a1f4bd8882a2202410820a8186df09a31185ee6bdbd3a445ebe1cb7219e062abd1930fc674c789275587ec7abcaad56f7d05ab,0x585c2932964f1dd44d7da7bbdb45f77682b9a317464e66b4cc4a4f1b5eff3740ace1a7d639a9b058ccfe25e4b19151d691822781d5235d1caf3a02940604ec0f,0x3a26d87c18d48d3acaa2f97c7f78fd3ca3140fad5cfa9a91666526ae4c0819ff4f361f919c60ef19c3d92c77acdb6bac07ab40a1599e3a308246b43e03cb7e8b,0xa04fb0626f09293538992f24a3f9f3a52d78bc26054430481104191420384c0a88609022083201d3ba46c482fab378e589b1353677b082be53de5861e28df07e,0xd964133447e2ef66bb05a3dd85d8258ebf8569ddaac159db30e780ec006ec5f310feebedb2d97a985f2f8fd956c7f628ce0fe9237e57aa1e97d3e1f785e0b8a0,0xcc3fbb2d5ff66ab843bfe23a7dfd725c972e82fc53f633b278680dd4d68778e3f758e004978baeb13d8f7aa2a6ef9d9018daaa56b0207ce473f63f815e819a9e,0x2408820a80824c63b965c9dade5ae5bc7cab4da9afe5491b2614a3db0a21745c7b1bbd3399f6d7fa661dc054c060c044bd50556878b77e43aeb2e15d65c3897c,0x7ff164cb3812e781ff7ae483ae6797a37cdb1a8ee8ef2b6569c9a2185ceb9f51fa8f05260768ebfcc7da1ccfef56ddb5f6da1cc228282182408820c85088a118,0xbbfb181c60718c69019a21671128df275be4f889f017bf62e784674c0313774dda907ed92fd73aa82a6037f073e0e6eefd3089057ca660951bbefce7b77dbbee,0xd1d94901a2ca658cef9744b9d73bb80a980d42227d302aae34b4ea42594b4941e1affc9b80b95f934d4d4c753fc753f52cdcd4f029f86b7265b04816dc1fd8f1,0xe77de4ee25c1fee7b83ef71ec25050231081104191ee7b83781439b49d3daf61d7f5af100226a040a301da5f2f8c4bc281ef1a2e31c048bc0127cab2a116c45c,0x3eb8ac8725715288c42dfc0e57ebc636631dea7065c81ff58fe27f1a754ffa8fff3e011e87074707443f81d7cdc49f5e306954652a83dfa374f53c963d031545,0x38bc87d29c5c2505d00c33f78b24d0340a9b2acd415f29f659c84ac4fd8fa041c90c6a4638e0077d6a07b01cd394e43afde36a3d4f7d3edbead2eacd5d0e58f3,0xb5bb89b1d1648ee3b953655fd82be5366b60ccb6b3cf9ff6c42399b453974e8ffb8b5af8f397d3e1175508e298004fb06b4e2055727780a562e54f9394f90fa5,0x318bbd9b2f7be7d11b69d3d0d0a81813b031727ba47fcfb1dbaa7fe3889d21abe5f5ffc4f818e25ff20bfe26664ed2e9d9a24f173aac9daae5cc9d3dd973274b,0x32646aba53056488144f330380442f6ade1451e64d5769c027fb0e1a87be676f2d1a422e1b810ff8d9142e185c5ac2e1d638b875e0c8b9f6ab7f77d757dd00c5,0x4a1673977a757975dc9446f3460930fc7d56756af2aaceaadeec754fbf0d90d5e3298ae797635b5dd62282116fcd4a131ac5debe1c8e5c5014783f54eeba140e,0xc47c1dae0c464f1f879a71f126704c057798542b577ab3480f8e027f47ea3568855168d9289cc70bdb3244fb20f61282809884082a1ae88a0988408820a8901a,0xeca41ac0b18b0f7e0b08a1202611042183a0a6e57657796ce5b372838d6241414198134e4d4ab2a6e172b362e34a42ba81897aa8074f61d3d874f231a9d6cf7b,0x92d58fdc3f755a49fb49296322b42098150504304821041d0530a604c0a88609020a82d48eec4814113ccc796e07eadb6a048a7b04f838ed2f9b061bf07e107b,0x6ea23df375e9155bd7e488a071f90a6f62e19564eade18c717458a638b8f77afec2ecdd8b02ab4721c1caa4e1e586f80b7f544f6e25edc4b891771325170775f,0x4c8bca506bc58c1af174a32b306f4c38fcab5eb9a21ef524a92b10f443d10f5b8f935052a9c5f4017147ce8031e98cf6140e97175643d99d99163e27bec76906,0xd72f53e62eb8e1680e2d803842c5a0f376936b6c7eb297d8c58c45185bd505911f0e8ad802b87e800be54c1c464f9cffa7afa0c8ad4f1ca13db33f77eb7df939,0x1b0481184408820c8b62a37a8bb82c618df6fbc5ddbbe4af622480ff89f041fbfc1baf61bf35103d10437e0f7767f3dfb307cffdd964493f0a9ac249161c7cc5,0x31a1d08ac54e505879e1c3f1afaefc4be5813b13c34d2ff3e06274c7454dc758e331c6efabefaf282c6fa386c12046110220832036090230881104190a5ed2d8,0x1c0baf02d4205e068bbac585daea36ee15d42f349360c418a1166823342290e2c45b71584f02ff3f15999f8464645c4596f991e97d7704605021041109713e16,0xfeec9efb1e011b973e282313c2b2f2bbe35b535bf6ecaec477e74ce9a23bf0d013b638eeec9f131a2285ebe1fde643a943cde49013b031a42f1d6f77aa69c55e,0x4c56e2a5959b7157db008a1726bc9f101a6dfc4f868c2ccad3057248b175f3fcfc4bad867269d69d618360944408c120c4307414a5070909ce2b8f7d583a75e2,0xe02e494d6c365da4dd77da4d303cd0a7570e32e1d8e3282c0a84811882183235d76c7e9e1026618782316f29b04c128280988418320260941404c420c1902cad,0xad98b32375b33a7a502cce9e9409055bbf7ab500f581dbcda47894fe2f950c63319aeff2e0b4ae643e7944e63fb5f39bb771514ef06f04d2faebe9d7d3b77c98,0xffe6f9f4e590113c83b50227d9d67144753929fab7bbb16728140e302acf6083b8d7b8c7a9ec7ca3cc1cd1805010fd0c219f468e5518cb0f861b00a8c8f9b2e8,0x7e632dde8f6c4a39a10cecb02699865799bd7707b1e66db26383c440a141b6a53b984b409f49446aa751782e6822b71813b03d75f38f4e7d2fb2e905faa6a8ef,0x64e3bf81f02cb37db877a05825090220c1519bc42609424048410c1916d9b23d283c0a1b1bab02a120262104218321f86a76a9a24ed6f2a7f65f26d043863f6d,0xb4cf450a0fefbe7c1756134f776ecf76102da46f69f5b26d63bf7a1ae2e4a6d762070c3005100d794711bef9f1d832fe2cf804fe8ea94bcb8ec6a74c102a607f,0xb9d7747fcb91ccb91df48b1d7ac58e31ec7b0c7b03c0037efe7a2c8927a985f360d2ae911dcd29928d252325150bf5e3639870100e71c64f55e5315cf858bf3c,0x54fbb4fae0d4ec1e5c7bbed3be0ff6f8fedec7c60cf405ec7c60cf17400f8b1ef9fa5bd529df1127cf3cf8daf566d51ed6d51e2c66d51e2e946a528c5ce9fb80,0x9c857503c6f8088110220822152cdd64c7b7a4c2dea886f0bf69cde52ca7c82d2631a702edaf3ed0ddb5e99fc2505043044105406fe9bd37a67f2e7006a897e5,0x7941958806d13df9ca36ba64e0288273b203d39e23445fc4d9c0fec81ab1fd93e4a312afe04deaf50d9e77ae76757ea2ff2bbf7f10ee67026c3f48b0dc43276d,0x4c3a3cde77ffb60aeffeb91b42dc7ced3c7b76620080ff9d85b0a0616ce3141cf0240cc21041104a538e27bf96428e7051c6a4552d950438edcec80cb93781b3,0xd2ab1f5f183a77400e7927f626d39eaf12fe34236ca1b67046b5f43f35af5c50fe87ff613a1082140f1d5e50581069220a09662a5b20728da3f7b27d9296246f,0x71f602dd1200bd872da7f1bd8e93e6b5e5e178c464f18edd395146fce35f9d7f38b9f8f6a3e27b4e5bc67b24284204ec07105d60adb73ce4498927b1ec32191e,0xa380ac59ea41d899cf259150ff55a0551de4b8f56fd29bc5fd56f40b23d36242baad62656c4a9c1c2b19819fc9a88fc3460c185c66d0575031256ae034971f5c,0x6eec2388a0a02611022083200a981f19ec93da5508404ec0d1839c923a60f40abedefb2624c497ae31819f46f318318a3bc6b3d65a3bea567ca1e433fea0e67b,0xefeb88a0620ba20b9e9fb8c9c7d650c6f70016145cc19f867e19fae]], by decide +kernel⟩
private theorem c77 : okE ⟨9,1,false,0⟩ (q22.take 1) := ⟨15, [[0x682fb670b3f2cffa4e1308a1204619022183a3a4f95c186329b0f1a1d6046ff1a16ec07efcff9cb0942408c220c15009d88f6b9d0d013b037e8480bc89968183,0xaba0ede4115a2b4568adbd455943e2394aa9dd5b65728a1c72bebc05358c250901308830540a5244678a95c67fceb4a3925a22128481184418860c803f1c6a4c,0x412d45dca9db9d5b5f59475587e935901283e6d6a902f077d7078610fb016d7cf996764e56f68efe58df6baf7cf26495e2d0b17e38cf4b448e411c7e9d185b05,0xcb631c872b039100e48afa70359df5df339a013598d045a86425a438f805af46e005dee4af7defac5f53ac1ee37f79bf1b90ab0a6f2c827c8110ba413fe8b277,0x30be6cca50dad7fbe99843c847264a815b43be1c86be2e24eb86db6a99179446fc49fed2da4a92524cd4948c8d08395b298b1516e0be77703bbebd95d6f9501,0x1204611022083201782f01daffdf48d0577276ab72b702f86fb5ff752b1bb576abf02a9c63818ee84e3a91ca243c5121e9d628d1ef104fd26568825a3688330a,0xfecf272040086ff595b5c60a949ec017a566605e0bf17d2340c079e3d7c366dec3f3e0baac2179f96642f4bc883892d13e490c02f2e6fe165d181782f192b06a,0x8441605423108110419085c42ea224b61ed42c52e70a4d069b9f7daf840abc9a8d0615e6911aa27a7bc08d1141183344293cb86d4acac9669cecb4c1592c9205,0xc62cdcf1c361a9ea45a144b6853a96cac9f4a55d97a52e75ce078e0d487be2a602a7531adadce04f28edb3fc58a570c5bab66ad82001fcad20567acf1cab62ad,0xcce0cb5ce70b63c8dc5f36060907e813b03f0a1b7be77930c83830355de24a943642acce696829f9c43e8f7ad03471bfc666136b4bc29dcf71969bfb227a1981,0xa0c98c85055ac525c1df21c5b451078ec13ebc75e8eb497de46cf2de7476904a850468edf5915acdd820b1397edd7cf9d833367295852560b80726d809d91dab,0x378eb2d53c54831b9004c12828198820832355042126d09102fce7ea335bd6bc74ee5e0a62a74f080956b196fb28635d5a1408e53a6795d72ad60e75ceae19c0,0x3048310c150b20e09412813ce3b670f615980243945a82a1208608820a80581509043044106431b89bd6b7282c120861102218320de0b08a0a06611042183a31,0xfa219cf731b3c3ecb02770604ec8edf3cac601f87fb7e90be6d486ca18ea82a1182420820a8695ab446c702af9344f428f627466137a92b42787cf90f9d60906,0xb49831bf95e778ac171c7596f56823274e71cec186cf3f8e5be5e0008faefd013298255ef15e9fd3fa7f4fd484c0a886090420832310af3dd9eec7a502a9a6a4,0x61dfcb655cd4d970f08cd5f8a27a0b82dcfc985372b0e06142706c09d81aa39ea8e793c75990c57c2aa0551b79dbea8f8b6a52da94d87e4ced782cc17acb6778,0xdfda83e030ed296722382fd9e5fea7d2d60076ebc8bb4635227a7634193bac21a3ddbb3defdd95e0e05ed732d930fc6a9dd31490d90d6a9daa7b4990d6a9c0a2,0x3676ac9882b24b43b088f105ecc21c3331e941771a437190dc9620450ef1419b3e86c029bcb92b64aec0d80c005564dde80e49af84a0a02611082083235b767b,0x24708a448e114891c229022045f0cff60b84a1204410860c8b2c62382e1284811042183216643e0e20e3db6e7e516296652d27d9f51ab0d589625d38fd500e4c,0x1a2280672d67080a6e1ca66852cb1bc8f4be95f0f87228dac7e35bd16836345f605c64d16e38f21c7fc7873dfa0b54715b0cac65632b0f9948b9f2505ccb3f62,0xee2c92cd2ed89c6490b308c0a8282184408860e8162fe7401782a1f48068d136533429658de47a5f4af87c39146ee3b4b760b03a93bee80d8a1896a0b8d11417,0x8de7c40596a0cb4871813a5ceb9c952ef20d7786a1b8e0a0262102088d1280674f1d1368fb846537cd5431fb6320da541b04a1204408860c857772ee5c55d152,0x151c7ec13c63f063e710cd025a809d91900d2138d76b1f650e636dadd0ad11c956bd32c90f04a120460906218323c32920dd0f1ca07a9cdbbcb04c804ef0cd09,0xdfdb1650dc9ee99e30b1e31b2f3d220bf4f42c50cfec9c4bde525a7231775f21be9de9cbd5eee25aae1d06d596ac2d70367080abf1cedc9428f85dece5b71912,0xcad6c48d566b8c9b1362458af9f6b5c0e4e37f6ea80e0fb1a00707c6c8b48b3d6a435fb802970cb792b1b55ad0a05e7cad230efba7ee929f1c64d899fb859dc1,0x447d04033a7e3f80b8f983f852a52bafb6ea2305b26d92b5ccd626d927dfc64d8960167d468b2b83f538db2a2d0707dc1fc93a2458ad9fa6582e5d5d77ad8e5,0x35520360b01e074d0edecb61a140e97197bc83d782b483937c0a2019402a55b1677bdacab6759d676baf2277b58c35adc9059c799dc82d4b1673beb050131041,0x36c09fc1a94e0510197e08c4603640db6c204fb8ed28260738ffdee5fd7eb3662732a0cd9b318bbc4c01e074d0d67ec99649acb0165ffa5bcbb9efd66977c9eb,0x7430d71808522ffc282901cbe305537c34582ac9fc299fa0af778e06f4fc0d95b00b28d1465f3c0fed0b22be8ef08f85dc6e1f689098340882104151bc8db1b6,0x5d6b33413cf8b1303141cbff63e4016705e8ca6c8186fd15fc64884d9b3540304b771acfd919f73c6278c046bd94d40bdf4792b23bb29a92b23bbc78b9413e20,0x59af25af3e65abb2dd160d83509023088410c1d05065f0a542beda0419660d42408c2210430644190284c797fee0036700b389ce82298e41206978ebbeff82a8,0xde01c9c6f931c05b04e7f9f0014add98031dde38f6cdde38f73f971dc90005fa12d810bd4b34b20cbff4b79709501bdf2e8a204bb5b34ba384449f41aa1e026e,0x918ee5168aa36169d8560617cfbd4a1b73ed203bc673c5c282621022082200ada1cfa13a27a24eb87acb5ce65c18910e77d795e5641a89eef1bbdcffe0bc32f2,0xa87563ab32fa44063f8f82bb93af0941282504a7564372b375990d2bf6657e05538d7104822bdfc1d415282985114a0a614458a9ca3a7e181511013088210c1,0xd3ef7bc05815593e79c00d4c9d8af9f822f284c5c0af8a35b7edbef1a9c70ca81e205fdf26f1fe4817643c60b2b1806c1efe44250ceac7560c4f06a120440882,0x2e88bb063afb261d2e0aa3b0c758b614d9de2d862d8640b24a988c8530ddd7f1efc7bdb6f163ff6fe92f16b4587cec2e4a6d5197bc53ae426054240c82104191,0x961649955c58f5a9d295dbd731dd5763263920b0fdc338141d3211ec0b479e1b3ea28d594b590af02634a4fc172e07fa61a91d49adb26bf7ddfb64d40b289a22,0x8433dcb8c0e37783d2a7033b0072da1be9287233aca6f51f0e6b093e167c1e5def581370bac88d1]], by decide +kernel⟩
private theorem c78 : okE ⟨9,1,false,0⟩ q23 := ⟨13, [[0xff79df31ac9f384fad465bfec9ca85fc1a651ad58102d64f358e6b68256f008d9dd1aae7114e2012b7de13488ebbe456b83c8d6edac2308246a0c457f988c9d3,0x7a40bd038aa656d6f4eecbaadd34799344f9c1597a393c0824ca9bfc77dc71ac72df1d47bfa55a1657f4ae0dcb955f53e816457d65d96845979965b3c4396b5d,0xab7ed95addfa1e45cc88932fbd5a5e7a04f6e786cf7e656ccad995b32b4c2bd49f2ba3fd8876e3612b745edc3a4935b0a61d2602f172933102347811a8119c02,0x40a0077f7be0f2946179745c6abb53c334871619fed2646bfd91cabfac8d705e0bc1c0cf21d5cba4e56f4ebd05f9d3b281dad34eee61290a17cbe6ed994866ed,0x41f7b397f420fb0dfcff25bd509cea1031fa32ae1653f2ec8dd98837649df9767907e7dccc35adcfbf868fa3010111b1abcaf6b60a5c957b7468ba490e1462cd,0x58e70201f9630397265a064e71eb75dddc1e2f340eb79e4ab7b0f9ff3d9f7e58df8059a8c3bfa97650e1f181dee1ccb7a7e70415b60bd240daf72c15580aa318,0xc1297f3334caad598d36531de91055ae305b7660f54bfbb4f2413fd3b662799a5d199a708bad4ea46adf8288e38eb75a3d1f837f96f2edade279cf669dffa168,0x65a4a0d1637678b90f0ccd787c78eb197c7be81e6a8848681a7569ea37dcd231c9696a8f66219755b998d34ba4f39e1ba107f8e7f9b190073472b0d80dc5e76e,0x4c42044305439ea93ae05120d3bfe84567d2cb094f2e55bf7665ac0c8aebc5cbd6662bbeb1f7159dc4f58eee013d934ead13ac95cfd40363d1ba35f55902c5c,0x83ad7ab05c0118cebbe4424898ef39156e996e49960941408830440529b0a3b0c53604a0a0860908218321abe3fc6aed5f3dc04f34cd6acd6ad601e4b49eb424,0x7943df8a4677c189c7cc26fc75b4150502310821041900a8281188410820c80a0eaf8d79f49f03ede29edb8a736ef8f26fc75c7815050231082104191e013891,0x115469ea818fd9766d8b5423aa122dac5b40c28eda3668f382038cb24b88085b216c09b4e76025297ab1ff9db63cde444f8ec3c0277e69f098c09d89fbf8e4fd,0x4545d6364ec169d082f6c162f679f9506cdb78c52e33d927b7183bf62afbd7a3474f9ad43e827af32edfeaf2ff9ade864a051899174c894ef1fa9f098f00355c,0x4a28f6c6fe19e97658e9e82d9939a529a071ccb48891a8b4a846a2f250094bffa709bfbde376af5cae75567f01fbd314d3d1a0e7c432da06004f44d5276c8ad2,0x4137c3e05b0e6185ed528a87e3b43f2778c3d8f6150db688d2bdc6d7b7e0f817ff1a67d460352c3c6e4a0ff60ea106a50c367b11012c7f4792b196b074347e9,0x58e49776e5252ded177b03c34310eea7c0f7b4f71910abf2ed1bf67c5c1c4f97e09edccd990f424d0aca9c1f61182410860885e4118241086088f7bc4463afa8,0xad30ff4811022ecd9eb92b3345d72569e7d7306f253d59f5c6dd88d94027667ed3030ff5f54c083a5f4058c4005d5eceb3897e90762a7148e5b8f0e724e3d7b4,0x4c1286611022083200d261e5fad9f578374e40506cc2d2bfd97383d59906e9c825090130c82104190067acd362dee4615a78681e3b4e841859a933968d070123,0xa8524c0e9cad7ac6b2ed711de3688eebc91bb0ffb0537313277b2d9493923a4796dae84a198440822123847d4026094330881054247c3b098250cc2204410640,0xc93aef6bd809e71bd013b03b400cbf6f108b1b92433371618bae265a4029b9ba995ab3e56acecc4423995ad02894647bc68cc7cc98f9b3e6c4ddb4f2028366b4,0xd72883d8984fc09e418c804cdda054d2d895a724b437b51ba362681cc8312f552f5a3b05dbeccb482a14eca8a5c451efbad3ee2302a1204608820c8027c063b7,0x42c6bd29d1f9b7e9ddfaac23de504800cfb9db67fb8daf71449becfb0b4481f17a37efdb4c22fbcd6bbd219db21c5a121b61cf47de1103b883d652218c5a26a,0xaae6631b128a0bc22e50650421a71c4220ea0affb135d5527ee623327871991ec28e06ef7a01f2e296a0278670dad6bb6f0b922fdcf707c0e7d0f115c577b8f1,0x5f4d89f40cff1858331bae19ca49c83da4e0c0b51a9e9825050230c4105438bd3014be3b54b37250c301df52976cdb2e418e0e621dd4d182ef45d86ba89351ae,0xed094131041044467d7174d5602836717ee5b7b5ed25039bc628329f6c3e3775db3485f16d028e5f16f72374b5d6e416e6172b4c9d276d5bd79386a7ae2745aa,0xcfbd204ec8edaf6bdaf69281cca3540302404c22044305426d21fd172ee61fe2c286fdb294d87b6840d1980929fe86d2c7464b1dc62e361cacfc8051bca5a3ef,0xd3f1ff124a23af2823e65a4a0f85cd7f130a2cfe6e6f2968f69682a118820822137f2b3dd9ee027706325cdfdb64b8bf6dbd1c20bd7b47dfda1282620820888,0x1304811060a83eee1c0c0b02a2202611020c8529d84e130282182420860e8dc2004a08a0546cc6e864e1b833e3c19f1860ffd96d2da5b484c128262102218320,0x1ffc0dd25ae177897a260a5cfa3c60957912e9832bcabaae85cf20c448bd29223445697c3c9112a282e130282182420860e83505c26090220c1504889515102e,0xdc9286701f65e890280e604ec4ecf22edf3bb307fce6cb6a4aa9facfd8110adf7016658c63a4630fd9d9325a3c81deac7cf9290c9c05468fc131f8cf4abfab32,0x5cbb376d4df5cdb0404fb6c34ac1e37993292cdb8ab6541bb2365ef5e640310bcb5704fe5a96a5a96a057b8fd0ce03e92c301f01407312af7a0847b2cdb8af73,0x558e32955e8019e03b4b5869eb1426341f2505e4a6952d2d5d2635e1a10bf80f893619732df7af7c293c9da3ab2db626794260543410c220843074013bf3e6cb,0x1770bf58adc961f350e0610e135b5896ae93f41e47851371cf0a23bc4f71b4289bfedb738ab69]], by decide +kernel⟩
private theorem c79 : okE ⟨9,1,true,0⟩ [initEqs ⟨9,1,true,0⟩] := ⟨11, [[0xf24b52ff6846fed80a8f1a252dd6b775ad52fe2782a913d6f691412940ad99bfa9406908a50593d34a4ac922a8c6cd038403e93fd208d014283b427e69813b03,0x75fd6fe15908ae0d90068b83afbf86e15bafba610f87f44eccc83bed3fb24bf593de14ad6ed0635245bb1e010249237f4a9fc8423100b049bff69dd6b54b5a90,0xd71302af035aef3c10e01857f615c135b328ffb2493cbac04f20d13f91fd5cb80dd7fdbad77a036694a79294123a1c77c13fc98640f3c7f1ff71fc7ebf2e36cb,0x61aee9d41c2a711c388a30861045184d027906a418a44f59ebad29f700a369dbbac17f8bd81149f66424ddb63ae2602e806ffe37582ff30908830fb32126edb1,0x9e61a9769ed3da54a6aded22e0bc326ad051007e02b75ff3dfc2b07dd6ed3edded6a5585e8eed2dda5b5f827a837f15df6176c0e72c97c8dbf81f1566eb7f6eb,0xae113fc76590ffb4eeb5a0a91018da93bcc258d584051e4dfc316ba0b054f27c12ae164d1ee52ed236c6d8dbe49b4cb62c1c5e65921e18470c228cc023861140,0x2ded36a961051388145537f3db070482070243113feb4efed8501977002a97f295defe26529e5790436c6fe7b60e0ec38d1027f93c7f1f8138fa29cab8f571e,0x94a528343934efbfdf72ec1c13aa18554c52b7bbd66580e376c0e0611c288a3132d23013ce352fb4a56e0f3404edcd12e1fd71f6fe15fdfbfca4eac756769522,0x443cd1a78c63036a03443da8706813ce352e311291ed6fea4f0287a6253eff5fd97db663a17dedad4549449e9a547c2041127355febfb2fb6cc742fbda46d488,0x809d91f026ac7c485cc31b748296ee80d4d40108a56a97f7691a79ed24c09228fba769fea02da02da0246eef5f7d79033d062bbcf03f3e618a5fd2af18af470b,0x2608820a8b412f2945d01282a48a39c04c05448c1e43bfce4a734e413cd9f09ab0d4b8003feb154a8a2a805540fd704feb80adc13f9aa27ff096a813ed4d174,0x110415134a40a88809824082a04404c110411135fc08ab0dd5a2e7f0a2ef648552f64a0c3d2252b79bb6813be9ba375028927f7356820ae82a09fe682a902a22,0x52ff05e0bc50409e49ba64d02f05f8a9256665152ffd7e84004f80dfe82c2715d9ea04a5a61903cebfee820aef63a7b04c6bc98130d6a44c3faef1300544404c,0xb7a84fb534434a421aa4d32bfa5269fd51d64980a091fde787f1cb43774c0ddd7e8221f3fcf044c67800ea92e673652ffe6c28204f20e3af87f1c94252776651,0xfe8b37d940ae71a27f23fab9701bae79dd6bbd01b34a53c94a0e450e3be0f100c3c2b1e3f8fe3f8fbafbf90f87f4abd409e41a2e0ebefe1b856ebefe43e1fd13,0x48e04f10d4a60ec1037f80b339f0b0cca9a137124208a658bbf115d96d6f4448e04f08f15222cf26bf1c0b8b9b1a0e05820c2b9ca5da77dfe6a036ef2176db3,0x6a9777fd165bb029646fe1b8ae04c307dd2827f0ccd7c6df6d6a56e4304c4f26ca8995240cf91f74a13b4a905cd7b3ace6a9ece124208a65a0b0b59d0eb66ed2,0x1ee5246a94aecab8bd6635c0a591e5f74ee81b8561b83f69ed22284117588a1045114208af465a9465a1b32d1180430822db97601340a599f69ed31ee52f4524,0x2564954d702d046fe7b79ea0f9447c26c013731a6163e884997c8623dca48d2188f7717c6b813c33f1dd1fe43bf857413ff9fe7fd8252a3e0cca545e418d6431,0xa6eff8980f551bf9ed83840ae34c2170c1560ab05584c0980ab3d2acf665d7b7fa590db17ee7b805470e4ad03f992f92f0afec984d624c087e43075d6cb43ae9,0x1cd5fe260a44c3dbbd96a5ddf9256495d491b66fc13fa1bfd04ff41505413ff0cd042efe19c3214104d11e1889fe4bcbbf42bfbed3da51aed2829d6801aba982,0xeab4430822dbdea13409e51a906291005ef5fb2e7b8148532613c93719eb1f8cd6a4e31573eab02d807bd06def57f8142a3981a52984eaef1626843a53c409d9,0x2609042083a25b02b2e65c8b051206fe15d05f69df0504304811041505d818f83d78fe3e4d536009238c4a7e4bff55ff2eae3ddda66bb4e1a2c2f16003854fd,0xea15b83f6952141ed24c1f08987f018ab3fe261fca5da54bb4a94d4583deca446f608c5c8aa28d465b0f3777707f1961d6134228a24841140d0822cb60b08a0a,0x31b9f1a00056e0bedfd707b606fa0fee6a8574105741504ff356a95b407a501282244c1c1970283e60f21dfe72539a720ef74ed27968badd0215ffa57e5ed8c5,0x7cbfedc13fae1fd70fe6a89ff022a063f7344a9e]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c80 : okE ⟨9,2,false,0⟩ (q24.take 1) := ⟨13, [[0x70bf4bb15643271c6ad05251b3839b329ade3ed4db71271d741741f780bf7b8d7414364bc4fc8b06b6204f83b1d0d36fd8fbecfc88f1a4966b323728d12c56e3,0xb5706db8938ec13de3dbdef5affb4b02c8b063e100223617ec7c9e3f55be033fccd4279e648c4cf0e1fbf77e22e7e4bb836ae130c775b5410c440a002d6fd890,0x6c6b78e54827f01098250d02304821041d1dac1304a1a04609042083a3a51c7cdbbffb4a97ddb6029aa7fcfe65c48772fd909ed06c1554676e1fa8d9c347468f,0xbd253081e9e05480c64f597e79d940dec9900a3afbb9277127549503f3e2ec80ba82a2ee89c074da3e2040ec0e6518ec89cba3119632fd9320106ebd4cfb9b2e,0x6db0154c34c957c6f79593cf9491ca150fccfc49dea9c5f0d663f80177be947ce25c4b89713bca1b902da92d1b0295463bd538be3b8fe01dc7be947cb27593d,0x67e9098150901304841041d005e1b74fbc83cb1f894c83c59129fea9a3a9fe821312a7f7092a24a86a21451d125724fd28bb927c93e49cf82e8162e902a205e,0x75695a5695b628b02bb66ddf19e3273fac01ec679ab43f8dd92e17df28b0d20a6d69ef9bbaf24025090330882104191d940d19d8862aa048546449fae624e05a,0xc7508d4508b01c523b72e337f8c685092d177d6bce2bd55cb104006ab3fbcf275bb5bb5bb5bbd25ce00cdb112e05680fc63f11f865f51d638ebfb1e4bf79445e,0x55c3ff4cf2e06fdea4e27ec303505d999e50612160117502bb95576dcae04f419f7f1c7cf9f1055d05d046a157d438a6d70f6106d985a5edf27c3ab7c9fcaeb1,0x81d54402b407154efbe77108b742a4bd052c119c58c3ff5ff5d10160b01f2d32afe46b3c17d53ff68408e34e3e0ea729213d4be91fb5aabb971b748bab27e99e,0x9aff94cc55597291813e39dd34e775ade7763b018a73ba9b10261a4c6bcbb498bf8a8360d42408c22041901ee4b59e96058350902310811041d110ba81861f11,0x74668f2e61f9a76618eb8234433300eb41e2070bcc812fc120ab77bf7bbae677cbabaf2e83b7c5030cbe612ded6c77bd76aa201179ffe807100fac92016dcfc7,0x384aa71ea16a93b7ff92219771567066a80ad82b615bc6cfb3f2e19df975cc9908aa938eb19e685601527aefe64f73132b66556ed9965e11e4702c3345bd06da,0x5736346a0a3506425ee2b6f71b77fafb267d8a42ba41516a12840f753a1b02a12046082a3a91ac30fa74b74b758e61f1088aeb800ea89def881c2b342c9f59d7,0x38a063966f40348314fa9bf62941f857623d75d96e96ea4abac46788cfccc421841e8a61eee61f6cc814a852a61f1605564d3e8b1a1c8e4538a1da6feb8a59e0,0x4b1f5541e83c97cd81cc734dbd58984db6dda9bf169607dc0e8b2bace6575c47febd018df6f3f96619b6814af300f20d3ac6a30a751babf88fbfd0b19b9668f0,0xa34c72e8425ebdafffae2146a8c0389fac9ccec7292cd12d1ac3786c0a8481184408820e8f0187c6b2d0f74afabb6405180c9d2745b18853beac3fc36d64ef7f,0x17f804ae1151350d1502c0a88811820a89ccdf4cb0520c6c03f12ac0a807fd0b03f8e54892262aecddd3e68403810de11e6db89b47d80de5576d9e5be5beb408,0x581aab8a59f52016ab3abbb500bd5aa7d29cd1ab2ab572a6876b003085f2ff012825590451a636556ae54d0f672bb055555c6a71111a77a7b9c0e5b1fe75e047,0x7777d9dc8eafa2739d73abeba209412ac81fc434b90b00a6fa28a7c12c8b50c0b02a22046082a1550216ae367260f1b4c5aca1ebf33b9390f0cf193f69da2c7d,0x4273eee24b2eed0ad9095bc49924c9233ca69a2cdcb10a745975b141569f38493bb4ce2094bc0e7219a4e8749f02647e5c66cc1fa0a8a4de62f7352a2f16efac,0xf8e502f446849d431c7cba7de853f7e7434f24ff9d16fc5f515142d6ce4dbc948cf5853b9b82c220461104218322fe204c2282611042183200a279887688d040,0x5ed6d4f4260943404c4204410746e3d18b1415415de4460941404c2204191bc99cc1f5e0230058151102304821041d12bec10584408c1208410640a093cc7dad,0x2997a207bfe6597455726c256e5d2b7893249924753a901d458932214e8b632f31415c7e8001276b306f76c407388fbbf7bdfe5c67081e5edcbdb97ed482dabb,0xfa4bf1680af39e2e8f1c264807d1c264804adff932470074c3ae783f208cad8ad856f126493248a169371fb8f92db67c407c2c7ac922c66f3ebf2217e0599cd3,0x29ab3ba35e32f2f14a235d2569daeb10a76ba91a7718d65b150be7530fb6769222a4eb81ce73c40f7f9da0729cc846af9257dccbebd05687c0fffd45a19ab559,0x757be1ee8ab82babdf5efc5520a80778cc2e777de371a771880b6310cad1ac8d61bcc3d5d5ef87ba2ae0aeaf7d7bf15480c0778cc772f14a210d03948656c747,0x156f7e9491180ea463c49194605c3c7ee467a76babeaaebabe83bf36f37ed3670ed2496400ab918302a32b6115661d00dbc6e34ee31016f6218c6b23586f30f5,0x44d434540b02a22046082a27337d32c1e88c7393f12ac0a807fd0bf59272a44913157e789a713495b34b325d946981501d1b65ffc2b4db1692e34ecdb8ab82bb,0xc23c217508300ae361071cad8e5bc98a75378bfb72f8f3ebc4aa261e61f4ecef1aeb4ee75aeb5d677919d8f3ea1a266601d683c40e179ce3ac81384ae012b845,0x83382674de2780cee96106db5889e2136f8e359a1f7906291cba1453177e230c5b2ba9bc6aa4b5f3292c6e6ff4c3d36cd81c9e33771bbb105a2e6ead501d6bc3,0x68081c313f5f5f938f23030fc64355e02af57ba4108b916987ac1383c68c0726cefe3968c71a1665d2bdc034c5df8396a1dff8e35b6839ca9a6340ef5ee88bb3,0x1a21c2df8ca32b1fdb135d7d717b4c3192e2cb0845c8b8c981857907]], by decide +kernel⟩
private theorem c81 : okE ⟨9,2,false,0⟩ (q25.take 1) := ⟨15, [[0x74ca0c4eeef187d43d972255fd386c673a0a4e3414e31ba0b50f417fe95bff247df43e983e8fbbea9dc5249c30ecd337f8a5d565e4900daac860e16c019e9d83,0xff3e7f171ca6b5e136200e004addf08001bea64a58574c985e8da2c0581510c210415050a6e664b51633543d919e0dbbff5ebab83bd485d9e993c5ec99b1b30c,0x325a7058f0985ea33e006dc0da2261e6e4d8ebc1de259e2b751598101b08adbf8e6b76b70ef57eae670166771bbf76d5e97d6fdcfaa7714830ecd13a64e215a6,0x9a132a97a32bd295de1955319b022f337ab6653efec37f3276a7a093d272a5fb8601647f2f037eb196afa9fd647f611001b92f34c0f3a567acf32d671c4b31d5,0x3359164c42bef591647f1cb621f72fa0c0d296a63d6e8693ffebf92bba1161814371cae54dfccaadbd4ac1bbc9cc026a7ec7f00fe7c4cfcf9956b92eb49fccbe,0x8f7611f1efec675d01efef32bfbc05bc1f43c0e671db0b840b23b0985ed887d6977da4a56da4a532dac76c7f693fc7a6ab4aef44609413088210419045830280,0x541410c1208410744bc0504304810447da5f427c167ae7883b5a39fe180bf8fac447029fa90cdbf35d6f02ae0d863d6e87a108fa072bd72b7fab7315f047988f,0x97bdff2c7d62ee833453f0b7e6aa5ea14664e57e8f262b2bf478aa8d5fec4cb658bbc76b9df4f3fccb6d3c7c0d8150504304821041d00b02821824082a3d0160,0xdbf758ecde7e177a08828c100a9cff2478ffe8f155470f3055bb7bc665994de171bdb94c3ad8c77693ed6b1dbfb0316300a7e41a07dd8e7202d0535931f9f179,0x5fb40a1699a0c12084fecb039fed80a151da5ec7d860618a4ae0d704e09e12b55ffe2bcb25f29a7bd648e34f7e215a5c445e654eea776ae657ff3dd33c588f79,0x770271fc7f5596b1d73ae7939480ce51847462f7c1a29f7c28330280be9764675251aeb5d5f58a901bef39faffdf7cb65ef7cf45ff68a7bfc7d238edf7ae752f,0xd806d56930b9d73a9019c8350b68f9871f0305b8f0206e371b995efed6e2957c7d6b881c4f42ee46fe017f1c0ad2fdd52fecbfed40bb527c8e5a3b3e283a695b,0xcec7d83cfc8757f760b0fd492ddea577ad63a9f8fa4705b6275fdacaa0d37ced2f63ec3090c493a82410c1204110426a622ee89615a34bbb650e37514f212837,0xffb81c7fdc29117d10c2585f17c5f4b77f4aa04bae3f807225d1889706f5a69b9fc06c6b1e5f8165f8ca2fe1da140de2f8bed2baa59f4a412aba9bc50be2096c,0xe8c14a577ebce2ce2096ccd42da3bebc7c0c16e3c081b8dc01f9faf7f6b714ad65fbd6b881c4f429446fe01ab1caca97eea97f65ff6a05da93e45c51a27f0a38,0xebbd10afab3e296e922877d238675ed40029c631fd147059e19f34ea090430481044109a988bba258568d2eed943191f5018dd6d0092b70f8f63763753763dfa,0xb84c1282611022183209a8835309ec9a87cb8e3ed13be02c128681184410860e8be344b0eb9fa5e7ab1ac146d9bd4c9e875dfc5c5eb41bd69bc475fc5d3112dd,0x89706fa5fabe7b17d86f87d59d98adf03a106e0fe0fb01f0157f37f4fa7c8011e83de9da8a1e6eedf53388810dfc17ef60e14cd10430160544404c2204430740,0x1118b0056793b1db18651972a16ec4e56794b8d170e963e18391fd130b423a14ce25d8173f4f5cb075ccabd5c61b24077ca2fff95177b66d1f1e23e0ffb825de,0x22a74df971fd9b37c3ff6420fb7e47497c5c73afe05587360f0609575793288d5d1e383d6e357b5aaf8bba6061e65a74d6b603c95e240e241ae28941410c2104,0xd919a7cfb2ea2d548811d617155a974da5e9bc5e08fbe6a80efeb86b2fca64436de0cc95a759bde583c323597f0acd325f03dd767d7e8b1776420bf127eebb2,0xedecf8331a04c300cd77601cc40b0103ae9eaa703b2075d397795c461141408c1104191ae9d43d272608088717d9bfecbf4c825110130411018cccdd749f85d5,0x3193ec1c6327d15e6fc360afeb64ab41bc360afeb638196c0ca819eeeec1e81de3272a0e3193942bc70d9ee15db8c5f41be8afeb8196c0ca818d3249c4c0f788,0xa837f083258bf9494f82ff01b52594b6821591bf8566cbfc9680f7fbbaadb3cefa931ee3033b76a3dc0ea3e835db8670294ab817c5573d0a946702b04795a018,0x1ea49646e7ea781a8f6076e09c460542404c10643467e27e275cf13ac506bb75467a8ce7b08a4845e2709c460544404c12041d0aac956bc9836151ed5703d053,0x4f8347cd640f4816ee7f45a963fedc5d3cb52c7ebdaf20f2d6680d191eb7f0a39aaa768ac94e1304a0a08609022083a2641a9fec2610c1204410543457ec0ef5,0xce2fb234990aa495e8d911cc409751f00b03b2d4b50981508c32084106404c0a846190420832107ebc1304619042082a00bc36086a06fc1b60733e3e055fd7ef,0x613e93840b13ee9d91a3e51dfa7cf0481bf664e7bbde873dcaf4deab9ac86ff506d573590d26f5e8ce06544d2cd4b52c7a54ee2e9e5a963fc083d0796aa4068b,0x9def4f1380e58450339863749da1ef0f275db9dbb51e46e3546789c2384c2202609022083a00d3422d06bb744e11c261101304811041d0059611685789ccb019,0x2bc4fa1fa9f8166f34bf4070b207a5b9a8f6e5aedcaacb5b8322b89c3ad2ad06a2b89c3acf5c4e01941140ce6181df5dd47f5db5dba615019559139b962837d8,0x88199081990fbe87b88b53ee5afda1b6bd270c13d4cfba3aacb684945ed0569d062f59618781024c7b817024dea98f4c7dedd46789dfda8fa0d76e89d344f5b4,0x4af25c4f8b92e0f8b97a74d76cfa5bb155a0776aa24ed5343c0e7319a840b037ef740a1b1f2d2ea522040b1daf7116b56a5d15e902fd3da08135fcdd05ab5427,0x936c2fc4f0bdea3d0c3081607aebd71cf886c5d42304a0a04609020c852206fc5dac0ee7706d154418160544404c220841074287a8784aa03b402da0fe10636c,0x1f3d33c813e7a0764084c228281184408820e8caf78e14700c93fecbb3fb580e3b1c1170609574ce5ae3e18677dffb2107d0113ddc1ca4181e66163fdb9a7d20,0x7bba7f69d992565612655caba652e6beeabfae2bfb26aa3d9d717d91a8b8c7cd3643756a81c0823663ba41d8f50db1f9d765f9d2757fae57287e3ab8a1fe55c1,0xa5136cf4ca0d18ce0b84a0a08609042083a0d4b5b6b64170941410c12084107474f050047d3fa791d96ac7e9e294b3dce2818938ab02d7a333f35bb3a04cfb2d,0xdebbd6a9ab9829df4d9bcc39874b019db7f610c74630c2146130282182410820c80981410c120841064652b6dfab295ca54cb51d86c1284408220cb26d947741,0x4367261aabeea87493344ffb2fde3b21067d14fc59f1fd4ef91f8ec841f7570b9d1af808fe5da20dfb829df03ecb67fd9bf1d3387ee957efc8e517fbdda5a15,0xc13544c12aefed6f1b174741b7705db4a60ba40b571b640e27c81803b2d72bebdaf0156d3c2129f81f024b29cdb1206d1dbf2c270ae2c7d164362e2eac5ae00]], by decide +kernel⟩
private theorem c82 : okE ⟨9,2,false,0⟩ (q26.take 2) := ⟨19, [[0xa351a574b5a8c1992d7c3e5cc94119a3e072dc7c3fc4790043779772618c2c25aa0ed7b5ed48141daeb76ab6f77e3801c5a9349b0c95600455645b8190a7bd03,0xc04bedee80b39030e9806f5ae648c7468ccaad8c41a0be71f54e86a12046082231b8e15b8df1be1e6125871d98ed7b1858cfb3f6b88fd67c9543292633ac93c0,0x495a3feb8e5926bad75a60c14a032a0797b4f1c7933007f29beb4330d62a21e3b9da100bdf0fdd4cbd68718005eef7dc7992deb7a16c7b466b37491c730e61d2,0xadb60bedb6778bf43f7d89f885959f5abc2f5bac56d9692e40059a8ffef937cddc7eda809e0ff98d84f05ee6db1920c4f761b1e0cfe2c5d08ffd689ffba175d7,0xf61893b0e28ff9a474261a477d475de3323b5e32194aa469dc6214a3795637e75aeb5d4dfee752dd7521c18e5baea40ec00dc9984b7d375159d99803e0405f55,0xe040058bf77fa77e3decd5deb4270d5eaf609aaaaac9e8da65b32e9da57292691b57f4691b57f594ef3a64ae97eb752aecebc4f044b13f5a1e0a5fb2059a8d69,0xe80b39130eb646f497adeaaddefc0c10bf64c10bbf8b1f2c9d6963163342f30771b6c77695f6df470c761304a0a02621042083a34484b9035b8fc618eeb68158,0x7dc0de981fd3153fea4ea48b3f9bf1f028c55b97c1115d02cd46b4fb0ce5699e36cd3d70b87eea651b30bf778b9fa6415856d0b1ed19a39d2471cc39874b07bc,0x9f39a94f05d6878ce22534e269b4e8005cb019c8171019acfb5b9c0f2e5ecdb37865ed74fce55d9acff3f95eb3eda1c075fad0f434897da21a696968869a703,0x3e0cd7fdc78e302027c9f38b062c0301ca03032b476802d0ad87bcde37a7be2d1503c54e445d39cc93cb202aa26a98f78a508b7a5d7d16c478b3083644f9ed44,0x4717f6c8e6096306b7960c335396ad4fcf5573d9760aca215945688b19b51aa27ec15553e911e00b22c898497702061bfab641a99bbc6f7edb29e1e69e1e6d16,0x6980778cf6f6d67ce918597530c5b0b2cb38c7cc85de0eaed5d54def12dc61ea19025f824156efdfa2377c93f89d954de73613a4ef582d88123cc1dc6df837d,0xdbdf7478ed96d7ddbeeea4fb3bf008c228681182410820e8118450502304821041d0230ca1a04609042083a0ce33816e71ad372325056797ab6105fad2383798,0x3097dbd288190ea9270bb9e33b74c93f4b16db26c11d6b754a2cb841082fd97899b6128133592ae55cd565a3a7efd3fd974ffd0d282621a7134b4893ca69def8,0x20466ec67d8cf7b766203e9833481404619ba0632be4ede9779825555de35d8d6d5d8ab68a86366d310169f24d40b838c20d8cbfa8cb0133b28873471f3db647,0xe89dc55ecec778cf7a9acf9d3fe5d588ed9120eed859a21f671b988e6b7f98eaa75312dc5c0e1aca7e143e5fb35e82a58bb40bd0ba6556ef71e4791f1f07c7c,0xa9f9eaae7b2ece7056517382b28837e837d3937a783cbc6f7b3e5be0b481c5b5e083bb602cd46b4fb0cda9403550113f60e5f58417e8a8282c1a888098441082,0x2e2e360edd01671e613940d653df41bf3b057e082e7105fcc80bb6cbf99016f39b09d271ab05b10245ee5a357f47c741df610f241e1cc12e40d6e3f1866a72d5,0xc2ec233ba60efc1edf2016f2e76b9ce726b0868e30a35031dce7434cfb9ce7448c79d071cd33ee73bebecf782c1a84811020a8f6a42d8f8902cdd25d4f72f73d,0x3a2fe403dc440b88819b9fff092c6f8dce3386c0a8481984410820e870f70f70f38ce258e0c6f8dd15c8fc0cc69b9df28b1db35ed79d1e409755a40db26764de,0x576ae345ce756e30f50e3af85031dce3af61ce73a27670d617a1d173d76701806858f890239d25d4f72f73d2e241ee80b39130eb646eb2e10736cf9367e106d7,0xbdb58fba46164713afb7c58b2cd3996bec8ba2f576ae345ce756e30410cdd72e106adbd625d4755c5e8e21d3dbdbdb58fba46164713af162cb2ce65ef645c95f,0x9cdc061db0fcc44dbe71720ac49debd935589fe0f0170811ad82505043088110419038d96f8fb2121f8c5e34a91ad1163f72e106adbd625d4755c5e8e21d3dbd,0xf017081dbc6b6f72d8067e7d908c4c7979c8d5c137757c3f51ecb3c20aadb2df99572ae30183756ea96b99f756ead79a3d933eadd105d951ae26ead50171fec,0xecc84930e34b969e957f55fba531b646d8105fb0b243b210735c824d9a6aeb56b7ea28e434281473549c8f3f9bc9f6f53130dbdfe77482b1277af64d56f7943e,0x8c42044107425a01db1fa116d0d3ddd1d87a15e6070089eebccfab33d2eaf2fb33af5cae578ed57afcad57aaf875790e3d7151d532bced840ef21e480f16cfed,0xead6e301a27bf0424f556af01b770d3decd29b5f55bb85cf80643292737e5a9bb734a6fe51a5375acc20ae27f89ff1b86d558a95cbf83c034559b57436054240,0x984408820c8ec8c56539719b267162f3195acb056582c53ac93fd53fb21ebab7a06577eb37bac9107415238e411b636f6fcbd1c51c58c0bae033cd300ed8f8b,0x1a4e5fd98ad80f9f8ca83d3e3977c1b55702154e9142e218c42280c9f2a0f4e8c71ed4085906b49eee8de848df4a4718d8cd23890e419092a028099b5a01308a,0x9e75927acd58cd833e6e4de69810ae971c831f9c0bef5de12abbc5b10e05e454353b8cae216c055b0fc6e0401ddc0ebd7d5b5b08add5befe99eaa93c34c01d5b,0x410820a8058151101208410643d7f4caadbd65d2399b6e3ca20f1d5be94caad8cdb72adca8d8658b880c925019c94cd65c261141308811041900a1b8f408c8f3,0x1208609042083a0653d6058350902304821041d03286c2a8482182420820e819465aec4abab4e9b14834aec59c7993d3f099ebbf3d6aeff27ad77225d02c2202,0xcd60756c6e0ab315b01f3f19507a7c72ef836aae042a9d2285c43188450193e541ea018e3da80ffe0d693c751d5b613ede53acbca752bf5bdd8a795fee1b06a,0x91e73ceb24f59ab173a67cdc9bcd30215d2e39063fde2f8bef5de12abbc5b10e31aee2a1a9dc65710b6052387e370200eee075ebeadad8456ead5fdfa67aaa4f,0x7a7b433d77e7ad5dfe4c6bbb77510a7643c5df9bcbb8f33648e51090eadf4a6556c66dbfbdb951b0cb17101924a0339299acb84c2282611022083200a5f1e811,0xc27dbca759794ea57eb7bb14f2bfdc360d42410c1208410740ca7ac0b06a1204609042083a0650d8550904304841041d0328cb5d8957569d36290695d8c73f32,0x11042082a2c73584b1e18584d6023de201981880660508010dc1d68dc1ba94c945f0b0ad97b82a6fd660086a1a0461104208320d3575ab5bf4c5cd188cb53ab6,0xa448f100fb9ddbe4da6f95b8eacde0179b1ad28d8837b4f8038806af37c024e4599cd3bf2aba746a760d8b0940c1bdd20d6e9f08860699229c81e58c6460a066,0xafd7b5b65788046802d85eaeb8045fe14ef0901924b0d764b9775322967105a0c6be358d853eb49e68d5bfa592e8a6217acc3a2efb1acd787e930f154e93e200,0x9816e96ecc6f7edfcabbe00dff1ca5482c988f21302756023cf56c932eb24cbaa34ecc53b2553b25442bbc39031dce12f873defc0a5f1acdd8312be613ded6be,0x63f4f5b0e7ac754049ec32c80eeaa8c59b3abaafa8c40b5e8c655655d20d85d7484b29adfb14c7097d5b3c50a4cf52641b4428b22a8806c0a848110420832261,0x2d04554794ef2b5de401680a88611042182a32afcaddef17e03ec7995b6c24411d6dbb007c9ded50b2745f7ba748d3bddda2c8830fd87f6f49067438e988014b,0xc1184420860a8d7875773ab0f5d4551602c1a8881182418322214ecae94831803ab4921301608c121043054654f58d6ee6206b458b5d94aeb47104c118441822,0xb6699330521993345bd8be2f4ead02fa765da2c88236d19ae275433459901bdef38ef34597c47f788516692b87b6bad7545059871795a651108f9b5786c5e582,0x997edd72b8e4ad72c392b955061fd3808711b0c0b08811822082a10111825050220415033710f7e078f6d9ecc8823faf1f3584b7b51db03af56075eb1b1d0095,0x6c28ea39161b8ad8433c86dda337a84718f522c66e33ac1282821042082a2fc8851c61cab961838c1c33e12e86a2184408820a8ab0d4430881104150cc4e59bd,0x2279a356fe964ba29885eb30e8bbec6b35e1fa4c3c553a4ffff180525478804bddee776f8404dfbe2b76fe59bc02fae35a51b12780b665399ae64e802d853001,0x9d5808f3d5a178cbbfec932e8bacdd9312be6132c0356bafdab24d7f6bf676b5eccf6b5e2fd3bc29d880ac3d75aed8255d322923a310195635f0bc6c2a83d8f,0x0]], by decide +kernel⟩
private theorem c83 : okE ⟨9,2,false,0⟩ (q27.take 1) := ⟨20, [[0x87b4b74c3c54431039487678ad97b90b00df284208410876b96a4a2a0aaeef7f0ebdff4c3c6a77250e885b4380e1f1b249a4d16b77cad4c18c71c16811819503,0x24b52e832e8321074402b76e5472b0f3757fdbeafb5482d44937f38b2b54d02aca6244f46d593d9a1c18cc0ed6601b02a12046082a399c3a4a6a78a9365777bf,0x2aabf20f38d107b8da6260fe49132bf04ac97c392fe095f43d4a2afb478095b65fcaa74f5a9d3d6a2c9a880c92642725387787729b0f051806858056f46ad13f,0x6d42464cdef5f375df30839818b40c138f9ac27352498d86d8cefae21a9caa3f83a7a793781ee5d256526620bc30d6fe816ff50b5aa739221976d56524719e6e,0xc662b72ed5a36ac1d649e0c000e5d5bc0356d855780852044c47ce27cc4b4eda508853b87b8cf87601abbbfb49aaf5ddfda4da4a47062806faf0c52b3cf6d405,0xc021598adadf7bdbd5a88870ccac7e1f6f6077c3c9433baf277cbdfa47f42aeb1ac93c18001e5a5f0b1969df5ae6bba2caaf87aee730e4db7e5c144c1ea6cb34,0x38dc73e1472f7880d6dd52e55ff6757ecbd5d73c31249bf9c6eff640ab29864a51b5729caa6863303032ac689d55c94010acc56eac76edef727830543e9749d,0xbb3f12faa542b352282d143099d0e381b56af6381bc6ea4ea4e22e82da3334a5d56442cbaa911b5548b300506ed2b49841bd55f603fc66be330faa85ed435a54,0xa2a07ea9e3418ddba6aec0b05609043048210c191872e73a7c526130f1555815081e07345df8720afc3815d80147727d1448a8bc981f9650ff5767e1d6d287fa,0xbc8d621181404c220841064716051c219bbca6c53f1b6334460d0131082104190700e0048d9309de06340580ae7e5f451d7ef02385879894312ea3cbf1c11c10,0xbc1686188c1282811020a81c107be869635fbd5fee2d1c50c63236f11b6337790a36c66f162022304a0a044082a066d8b0eda950fc3c696ed572e8ee1e522a13,0x4370942404c210419033737d5e8e0e993823332282d8a319a3822a84514d108a2aed8bb614aeaaea5a9f10dc250901308810640c7dc891522e22e4fb9467938c,0xe4678cedcaea6e7d940dc250901308410645b73731f49198e1b8480984410820c8c7d246638b0938470981508c11041900b628c28c3d5d430f7d9490db6e62fc,0xd9ca194321ec80c82d49c88064f695b243b56b4ad2eeb87683b41d710dc250901308810640c1d6bab1b2f181c470a22db749d320890513c6a79f2a7cd43e54f3,0x2052a1161e479ca9a104827a684aa4d55eab8c4f5e6947e0c8c5e1e70d4807be7bcbdbe660408dbd581d422c3c8f3953423319d7956106c3a86615f24c57608,0x37e7bf0ff575ff6d809508c756fef74fd4ca609e30f7cc78d5c2e2eb8716c3d1bbdada3639d4e4119aefad516ef693d01fd53033b67c3bcd94b9ee5d9813001f,0x34301bde1c82dc3c5e6e2f9bc9f45921a2f27de6e5e37985cc3c1d6dc6f30b987b830eed8519c168a18d7531d815603b1d81b78c2c61788ba0b68ce62fcf7f7f,0xdfda4da4a4703b206ddf659ca5679eda80ada847619bdebe6ebbe61073031680e4f1a25bfbeae70a32e90d5b03aaea625d535bc125ffc6aaf55fb5266efb525c,0xaaf87aee730e4db7e5c0a741daddda698cc56e5dab46d583ac93c0e281cbab7806adb0aaf010a408988f9c4f922c14eda508853b87b8cf87601abbbfb49aaf5d,0xd58eddbdee4f039487d2bfcb770085662b6b7def6f56a221c33275adc3edec0ef87f7980cef87642cbdfa47f429831ac93c0e281e5e23d83d1969df5ae6bba2c,0x49d78727a591acdb018dd80af25a80cea9d5ad26c32f8f78b17fbd48178a5a27a5a9db76619c4eab606f206570cf7200339e7abeb408398d13aab928021598ad,0x6647187b2b91df5101b91b97d16fc4193f64fd6718ed594f653825c40b2c98c2c9719a095a0d6fbef4abc9be95735507eaa93c33981908bee3719858a6c5fc3a,0x9a73c16982124532cdcaebe93e927ad1058cf3910280b02a2204609042083a0ea84a4c450285c691c0fce985d793ac2d8700da742966f76001f42f600db08ebb,0xe050c4f406660f59ab0843d777f55f0f0de1c9bc04fed5570205d3c6e33e0d0c5fade46ff977daab95020d53cbaddf0395ad09bd2d8774d8f3778b35777f87f5,0x56233812b41acad2aa055ccded15db87b70e33310cbab99cd85e7307130783c04b819d53aa49919a2fc67264628bfddf7fbbaaadcf4ff7452dcce4e05c0c4aea,0xfc98a4c1c169f90780f2c4d12df6e9305b0e8269d8972ad6ae9756ad5c6dbd5187b23aed995c8f3b5764b24b2767dd5d4ed2769fadda9ffbbfdddcad02cb27d8,0x981a6a77553c83f837c3643ebabd6016037bc3494a65f79c4d02cc48a06558c97e37b292fc6d3119dd3eaaf62057e3cc476a81faa7fba04e1060d46cda496850,0x18977f0b4998bb89331e9236c9e93db2de616c9e93db2d2e61e0b1024943f0c387b70f6e1ddd830f348dab198dcae8672b906819e73b55baac1d1ac693c0fd81,0x4a695d438f55da76dc52d16a5aad1068195c3ca00f823170c01a83605424084105461e9d195455d0d815090220841064782dd77602dd7750fb11ee0957cc0cab,0xb4f0c0ca91863d90ee184e6a17fbc5fc54af95159a147b49b491939a3e568aeda882ff18ada80b2e9f20c391b56b204e1d9a0c843b281d8d6697f7784e6d8a9,0x4108416b752bfdef7f6c3babdb02124a29821245ea5ed97b62ba6084915d80ea51da328ca0b02a2202609042083a10e124c160cb55c5857a93f1206564f50902,0xcda4994f6de570984509023048110c1d03237eeabdb6bca12d42605023048210c190108b4edd5427118130482104190129a5152384a694511c260542404c1208,0x89245394a55b72ee5a3bc38b47458c54b9ac62a315a3bbf02892675587eb356b2e8eae3254a4387a045711be50cecdb9efe82c1a8480984410860e812cae5b87,0xde404f988b78460942404c4204430743f6de2304a1202621022183a1fac409a2cff9eb777be37e3b6a2a22f684f683f5b1ea809d7a277d415090121041054489,0x901310811041d07c9b20fe1ce75c2cff664371ac20ee1460250b83ebc30b83ebd87b7d7b0faf3b3a483c3a3097507e95707ba47acd7a1e870e6b87fba394aaea,0xbdfd3697a36cbc12edcd52d0905c3d990f91a84a120262102208321b3ff04d5515119add5abf9117db2408ea481ffe6bc4e5486518d0fc798a6417b49e058150,0x378260541310821041919b605f2139b5619edc81fbe94460941408821041918902a1436081bc7560bc2e1a1a260d58baa1b2fd87fb145af4a35a43ac38b055f4,0xf5e4a39f854e39fae75879b40a5e0f40c5dfa4f6c4be61d27b6783c02304a0a04410820c8e943605bac69d45e0bb48260541310821041901302a0988410820c8,0x1041d01b82c12828098441082108bd7344268b6e76bfbe33f37676ac346705c7073b621b040c33904ea2f87e19c3e6d83d5566ab2aff6fa9b5cd94aea1cfebaa,0x8cc1325ba8536c83850a6d8824603b0576e5f38057cbe96e8d19c168b1903e9308e130481182408820e823715eba8f8a1aeafdb2baaf5ff6c0dc16094140882,0xfd42a2ecc8376b87d5566aae07fb7d4c3cdd7af5d56d755ebd282a7b573b036814c8183aa3030c7b070a14b9bf322bc1d9cdc37322bc1d91d5ba346705a2c68,0xa96a746ae5ab57207a522d5c810b95e76c2062e4b6807e1e37692939071dc3ca45427a51a2c6d852253081e94d3b7b57204260d023088210419119091b2613bc,0xc160941408c21041d06884514d108a294aeaaea237180b3c4ed8794fbd789db0f08e1302a2202608820e8e273d705a1873b60103df437692fa67a54e67fde069,0xeb816e0c8ae274e7fcdc322b89d39fbd71388e1302a120220832016c5191187aba861e262921ae058bc6feec4e6e587044ef7a789d0ec05b14640811aa15450d,0x3b65783df537556e5fb0e41aeeb90bf1b76c9d78d2b4bbae5ebdb02cf13bfabaaf1e274d08e1845703c4fa1ea920a278ed99170cc96cc8361d8dcaea6e1314fe,0x1eabfa328cbaebbf71e1c01fb03600c2c617b014a7aa9c1c839eae6cfe640f7dcc1c5c1e4ad75b3f7532f7575ee99e955dbd2e367a94e32bccae44b52d498617,0xfb696fb6b42d0cb28be48858d53d946b8f872615b57a51afe8e3591d8040f4a39e01859021304a1a04611042083a2504246c98385079022da0b25ece1eabb5ce,0xb587eaeadea79dd7df2e07a6f2e07fec3d82710db1a2ec417f36951c0db61dbd8ee8e0260941404c42084107435d097506b7018c4b7cfedd7fd81105ab35775c,0xdeff18a316c55d214de37ba480d57de1636c61b140d82ac800de85b1603eafef87eea570bcd566ad82b32b9e679b372adb13f7499b730e61d2c0d5da0c74130e,0x922fdb38de6d1b636c70a6fe0e91183408c220841064780f6c118250d02308821041d1d85d840b698d7bfe18ed8d5fb50fd9e65bfc33fdbaa44d312af2a27a8d,0xc29738db1a2c61617983b9d4f47036f1edbc111ba2d1c04c128681188410820e8bdaf6091826b22d8e6c39a85c835e1ee41f7aba255fdce67dd5a5fdd5a49fe4,0xae8e896416782cfac0b823a082d99388105980b73387494d4f155ae1eaeef7f0f696ece5b1020cc8cfb29f3f0d820929cebc5d35758bb576ae76894244a130ff,0xe9782f64de4395c870e6fb6438c6d86456685fff6f44b255bfe3515811001b06345f68dabfb890e09dea7edf29a75b5babef2217b3f3da107dc493bdf5282ce,0x4717ae4dceda177490984508c1204150a8f2afb478085eca28efebfa23356c32492ad39295db94d87815b03f9ed5bd1ab5f61288811022082a169500e2a9b07c,0xe8f206dbb0bb09abcdfc1d270f783b08461141408c120841074152bc6819f635f0287a9457dd1e5f74811e1025d4e921308a0a08609020c80984505043048106,0x8b7cf65501fe5d9f4251102204410542d55856f4ab89e956926d4922c]], by decide +kernel⟩
private theorem c84 : okE ⟨9,2,false,0⟩ (q28.take 1) := ⟨17, [[0xfd8696b7772b7ff4b25d93da7c556da1ddd276f1db4ff57de39a6822bc18cf0d6598330fdf1ba9c8cd7ebd3b8ca7198ad54a7074688298291e3f54f34194c6d3,0x40cab1e2696b6ef09cfd93c6a651e595b08a939b87921e964e1ff8aa734c553954e31565187706e9ca3785ca37b57034f063a46ee7d49fddd33c6409fe4f0d34,0xaa16727b402b2c64f569a26162ab62afe8a9c3ec0d974568ac83fb22b957d1a95db7605198c554c23ed85568fd4b1558cdcf291ed4b1672471babf57eae351d0,0x60cc3f7c6ea72335faf4ee329c662b5529c1d17aaa6055b8fd564306607002f58f36568b2ad0600440b59a624a9f7b0a6eba9fbc76ea7efe5f1972feff1e3c57,0x28ab3c3d2091e96c2acf0f480144f31d23773ea4feee99e32028927869a7ec34b5bbb95bffa592ec9ed3e2ab6d0eee93b78eda7fabef1cd30175eaf062c43596,0xf978b029ec62aa611f6c2ab47ea5a76be8ebc8d49cabece1a83757eafd5d23ce5adc0656cf134b5b778b7fd93c608d1e595b08a939b8788efa7d3b946f698744,0x75a7b36568b2ad06006f9376b34c4953ef6096a969d279353a7ac4f1a837e4b03c68c3242cfeea40a1c193d50909bb6b195e61946519515a2b493fdb2f3cdaa1,0x4a58d6341e52b1531f266f63e007a2cd5813d5ac813d5acae4763217b325485ec86ad6971f004541e1cb9b88e400507b92394f907342bfc990bd90ad0c63add1,0x820c8b0780a409ad4643395aa761eb3090b3d2aeeb2ab57496f698b74dec405bfd5e521e27e1f2e4f9572e403249277fb5a5696aa384f44b97746dda08becfc,0x31ee431f91caa33f512b1eab2678e9d5599298192a7592bdc5a8c95ed6fa956f2ac0b04a1206611042083a064938c537990c56647be167f29c62a22848198441,0x75c0533bc6e9298385df56d5dab8e1006afa50acf47564beb0478bef455a6587a9695df9841764fb27ab070740c7b88957962c69842005c78780ddcadeb28a40,0xd6e9397b1cafaff37472c5f5d66f7b07b93ffdf93ffdedc3e3b02ae5a99981013e4f91980660cb81f703032a864380215556aad6b3096fc50349f9725c5d1d71,0xfba50349076f4a2302a0a08608820c8098150504304410645588c0a828218220832264ab991a2a4e70e92672d4573dfc6261038e86390e53e07300c27791fa8f,0x64ab330bed714b57cdb572d418279acbb438279219650cb3d6f05f56b42ef6b42f209f602408bd93494f253d81c38c924de4e5d30072a35fa4adc62bee66da02,0xfda000d30181c5c3b771cd90addf48ec008bf57959766de1f1c3ba6c393c5631631631631637e0b08a1202610820c8a771a09354cd159b7871a4de6937cdb494,0x87e9f6610bcc587eb20a8881182410820c8492315948c54de871569539395bfa5192b8e94c298530d3d281a663492315294de871569539395bfa51a2e4a6aed5,0x2b399a0b61f871924e549cfd9a7a2a316b70f7a4c3ea2d4cff70347d5d281a4a3c3a49297371754e6174a29de3576afee0681ad8303e6476241ee41ec0fbdb1d,0x6de138776f298530a61a7a5034dc78749252f4546fbe8af4549cadfd28a60778d5dabfb47006998c0e3d1d8f550483dc83db897773d8bf9e9f6616325c7cf599,0x69e92661ccfaabbf5fd4d71949ebcd1cb58f1f681f703b55a9f1fa7a7bce41ee41efc17b7455d3ecc2c6f7c4abacdef8afdc927b329ece6f0f57d15272b7f4a3,0x2b3987fe94f48c81a05388d113d55557ec9f8ac55168a9cd5f4cfd66a67fda3eaaade03eac2e06d7d0febeb98d78ed72b9630a5529a69e66efc55bf9b48239d3,0xe406701b833f6abd57fc75927cd51ca529456879f36b52aa7821c0344ed9856a1655b39880e78574fdd5f9f1016fb40b1d298ee01789ec0593ea5f5e9e4fc3f9,0x3952d0d2d219fb4b599abcba6abbc779d2ccf4ff136a70e4cab86f00c78ffee0dcb8154a35f0ec7cd4045ddba4c263583635dc955ff804374f1bea9febd3c692,0x44fb038c56d56d5e0f016733b7fa790944404c1204151979a278c5294a2b43e64c580f92f5038403f0b4456f5a44b3219feca1e29ae3d9e2e50f74eb76cf17a7,0x1fbbc88c0a8282102208323959de2302a0a08408820c83e7bcf93e4f94bb0e926732f55ffb2f693da81c7439cbec0e601da3900271ef6be9a17f87b4922c156d,0x1ad2cf2e75f6c14b9bde5732f55e361a27bdf3805bfbeaede6fbaf3483010010119fab26226223871924b7a92e74dc32a35fa2bcbda49063165e8ec20de40d24,0x8f14da501c76fb41ab91abca1fb28dea7560ff6b25dd65fea57ebe92bd66b7f2bf665ea1ff4cfd47d6ff3cab156fe9e5eb2e4d375e57915b54b5c4b3f9901ab8,0xeddf6fbdd2d75588c7b3174bb30bc42f013eeac291c38c925bd407d5aa87e30162accb931fdc05cab97eae7f70ba06928f14cb5cb5cff4f24d97b41a951971eb,0xa90a92661ccfaabbf5fd4d71949ebcd1cb58f1ef59db40fb91daad498fd3ce3e6f43d7ef5fdeb17e6237ee5a3bc390c5bb0d16ddcddf86bffe0394c66aeaadf6,0x15a858b5101cf0a29fbabf3e202df68163a531dc02f13d80b27faf4f27e1fc959cc3ff4a50340a6e1a227aaaaafd93d62a8b44ce6afa67eb3533fed555bddaae,0xe8e2659763bc2ce05154d7c771f35011764c52d81dc893376d550e0f422879adab8f3c1338ce036f07efe3ac93e6a8e5294a2b43cf9b73ad4aa9e09240d13b66,0x782aac4bf307725c0cb31a5d985e217d59a5de56bd07f3eca39298b94c6f3366b76cf179ab952ce5d350c83bb563e845aa73f8ffc4dfcc23249e666eef977725,0xeca3419aa25d985e27c299ffb4bd64f9a73ec0ff02c3202608860a873ef6dcffe518fe144077f2fbf29e89ab82fb439f5c287eca6599d4b1525a60b9319bfccc,0x7e20ed1c8013820f7b5ed7d342ff0f6924582ada89f60718adaadabc1e02b966356924fc3f17a34b8addde2b43f43cf93e7f80fd81f85a22b7ad22abe5d219f,0x64a58d6341e538fc916969adfdf576f37dd79a4180800808ef22302a0a08408820c8e5677e94e7cf7e94e7cb9e9761d24ce65eab93ec4365ed24080e311ce5f6,0x6f5601edbe9f96e92d5dabfbbc81a65303d8676d9e05910ec56e896f99ab772b7fa53074709dc2996f774a66352e50622745c70e2d39872694f48d6040a7d1a1,0x1e3900b219a5cee00437ef0dc359b27f3c430422916d61c9f39877aa75b61f9702bf86fb7b8ab7db1dabdc111dbab757ec0f99f756bcaa7c393ca5d790e31e9f,0xe1f7eb95cc40ce1eb9878a5240a8681188410820c88efa4a7901659387563cf7616381c64321f207be5ab4b17c5fc5258717f0f30e1e0a82611082082a18518e,0xbbdaf6204169d1a8d5a5bb01f8899be533eaccfab23b33f288ecf601f871a1ba78dd27b65fa7a0ff502c786187b4c10d75bb68ffbfeb2845a07513dedec93558,0x8480982420860e86b912cae61d4ac629557684c0a04611060a82c25123805d526eadec87732307ecc3007f04d35da54a68df879ac383a89cade78d67912076f8,0xb81643375f2de5178ae1c7354cffb351209413088210c150ebf8ab0962935cd4b876b9c3cbc1aabe565e4bc5e44481bfecc2046682d523cbec91542cb9302c1a,0x427f5b1eaa0fb355785e25ef2dbd97dbfbab06aae573197987ae61ccf6b9054230c821041515ebcb5c96]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c85 : okE ⟨9,2,false,0⟩ (q29.take 2) := ⟨21, [[0x5034695d2c6f460cc96be1f2e64a0e8904b7c77ba0fc7900437791d26185ee6daa0ed7b5ed6d4b1daeb76ab63983801c59f5c9b0c9560045563be0190a79003,0xe61d2c04bedee863a01874ba37ad756de9d1a332ab6310682f9c4601a8481182088c6e3856e37c6f87984961c7663b5ec61633fbdae23f59f2550ca498ceb24f,0xbd257495a3feb8e5926bad75a60c14a05a00797b4f1c7933007f29beb4318d62de1e3b9da100bdf0fdd4cbd68718005eef7dc7992deb7a16c7b466b37491c730,0x5f55aa0ae2827d17fa6806c0a84611020a817fd4b7252cf643be724707c05204ffe33cddc7b6a5827842b63613c17b9b6c64831cddb03971634247feb44ffdd0,0x26b5190c49d87147fcd23a130d2cc8ebbc66476bc6432957298f124160d4240882104191157018b762a2ac36a19d4c149d8d880b09984b83375159d99803e040,0x40ac702002c5fbbeb5f1ef66aef5a1686af57b04d55553d946d32d9974ed2b949609b57f4691b57f566c5566db1d133a8a0159a45b433b5257062fb0973f0290,0x61d2c1ef3a18e8261d6b0de92f5bd55b75c0c10bf64c10bbf8b1f2c9d6963163342fe46db1dda57db7d1c31d84c128280988410820e8d1212ea0d6e031860e5b,0x24f9a926708c228280904208322d93e08c228681182410820e85cfc0a409ad46434d0a678db34f5c2e1fba9946cc2fdde2e7e9905615b42c7b4668e7491c730e,0xc80d3819acfb5b9c0f2e5ecdb37865ed74fd341d9acff3f95eb3eda1c075fad0f434e39568869a5a5a21a69defccbbdf7f098250d02304821041d189755c92f5,0x81cdda5d77db64f143dc3c88ba70cb63160b92ee2c035126a98f78a508b7a2de82d95f4166106c89f3da8813e5bbcbda9e06c10d47be2534e269b4e8005cb019,0x6d46a89fb05554f4a47805bfb55fa5538fdb4d9fa656a30bf55b86c282c0a88810820a882c1948b02ef201b30337797f283b8cd92fde410819e5c117e9da001a,0xde25b8d7843204bd64156efdfa27655093f89d954de73613a4ef582d88123f91b7e0df51c5fdb239825981ae12830cd4e5ab53f3d55cf65d82b28856515a31c6,0xba230ca1a04609042083a04609414084105419c06878d69c51927b33cbd5becd9b691c1bd8db00ef19ededacf9d230b2ea618b618cf6718f990bbc1d5dabaa9b,0x5165c208417ecbc4cdb093cd9ac9572ae6ab2d1d3f7e9fecba7fe86941312794d2d224f29a77be36f7dd1e3b65b5f76fbba93ecefc02308a1a04609042083a2f,0x825555de35d8d6ce855b45431b369880b4d9e006978fb2fd632fea32c04ceca21cd1c7cf6d9204f98942de9440c87549385dcf1765a649fa58ca893608eb5baa,0xb87bf1cd6ff31d54ea625b8cbcc3594f6887cbf66bd054b176817a174caaddee3cc70f8f83e3e102337633ec67bdbb324be983348140461744062dd24ede9779,0x5b08f984ce25e801f6f7573f029026b5190cda9a1aa8089fb072fafb366c5414160d44404c2208410746f7fd9d8ef19ef5359f3a7fcbab11db222e418de87d94,0x88417f3202edb2fe6405bce6c2749c6ac16c4091d4b57f47c741df610f241e1cc12ea0d6e031866a72d5a9f9eaae7b2ed102b28b9c1583be2f917be6db36f1be,0x32235031dce7434cfb9ce7448c79d071cd33ee73bebecf782c1a84811020a8f6a42d8f8902cdd25d4f72f73d2e2e360edd0c73f309c946b29e460df9d82bf041,0xe3386c0a8481984410820e870f70f70f38cf372348af1bc8fc0cc39b9df28b2ea747ebdaf7baf5f76fbbd97dec2ec233b8d83bbf93ad16ec676b9ce726b0868e,0xce73a27670d617a1d173d76701806858f890239d25d4f72f73d2e241ee863a09875ac375970839b67c9b3f6cfe31ee745fca2c8b8b5e716bc2589270654568ac,0x8ba2f576ae345ce756e352d0cdd72e106648cc4ba8ea852e21d3dbdbdb58fba46164713af16319ece65ef645c95f576ae345ce756e35e10e3af85031dce3af61,0x4eee36c6df4a06f0cc9cf8ad6bf15092bf28a2f37640a4d31baf5282347ead0cc3f72e106648cc4ba8ea852e21d3dbdbdb58fba46164713af7e0c67d39901fec,0xa8460941408c1104190e296a96a96a96a8181181408c2204410641f236c060ef05fc673e7b8e5a19e40a0b31fa43755bd717e5f67108c0a04610820a8aadd29d,0xa08609020c820664d79c4d1568ac0c61d9a1e3301f24002fe33b7f95f817e49545f642511022044105448140dc35a273e2de7efcc0640b0b5ff270a70b5e2065,0x9f2971730ee2818feb5eb5550101c573b524011571ba5c00271c9f7525d55f7c788710317ddd7b5ed7ad9beedf7426114230481054014e73c4e93853842304a0,0x82238c198e6f1730f0300765ae57e9d7b5e029ae76f6420ca7e07c092ca61c8b440c2d5bb5d59fc6ead7e0200afbf3872b01504c42044105477e94e7cf79f27c,0xe7a0333c6065251dad6f5bf12dd9c6677b55a1eb8205284eb2d6edb9a77ca6f84f245d92f70043bc6c1af032a46241899cb902f637c60e836ee719686a120420,0xb3085ec11bf2e0b90f95c0a149ef927449ebd7b2f5c00ccd1b6ab2d6edb8eef91de0eadb54520f41feb386f3cc37a2f74c7c37bc72ffa50dc7c06a20de9841b7,0x1599efe67cf8f8745d7b34c0ac85a4764763b96fc30ce3b346702930c7e99da93a931dae3ba796aa4d5e3b30b1f051cdf35e093a75caa739d65c0496de6aae0d,0x2306efad40a00c7a12a584c04e629557fecb7a87db5df94ea1f6a326feade6edaddd1d805228daeb5d94c308602f29870ec703c03fbde2678ee377207c9df50a,0xafc7812d3307eeb2f311bc5f4b1722a14356e071bd857ed5dabdff6119c2308a0a04609042083a39209558d1b6b5b4ddbb88ca6e2f9bd9f4bdd9043cc6c1594f,0x30816c72a5e836c8c784a2202610820a88bf48bf47f8b65cb95a0c2c304afd9c6e15c3c744b1c3dc4298ee2e30b5e97a1a9613c829c5f67dbf666f7993acd659,0x41102e81a37346bdb5b5f53dee0405f55ac60e630920526b8fd5654f101ebcddf75745a8ae0f662e0c5db45fab0e5820da71f9432fb64a9d4e753bba97819e9,0xb00a17303d5898ed8ee641308a0982088204f1da63eab7e0caef7995fcafd590a07e2c59f2c93917dc03b9556311de57775dc348bbd2ee14c6afd25304605021,0x40cc8721eeb78ec13600bbb00ceafeafe92e0592e403370b3e0eed4762d9e30c07e407bd8d4a534f8828ecc05fbb65fa55bb25ae47c34f8d9e6a5bc656145632,0x43c32585e334ed9bbc0a1418646440b1d5d48746f4939c5e8cc858e7799c380ed68e99389a6ae331c96a1f69b604102f1ad278ea3ab756cbc1284809882082a3,0xda2fbd28163d82892f45cf7ba7de9effbdc00ce69ee09ddc0818ee1ade0acfd705f00283bec2e720c7f1fcb2033aa831758fd7054d2781f9e36db836e79df5dd,0x48e4ff1a677d041548e06d0cdde5524888649db05471d72e3ed14bc01b7adc06548c5234b83b6be4ed71f67704006fa755d5b356cb07000d8a1c390cca53e8b1,0xce31bf0fe0dfc24ad740a6e1f3c278c8655e4fa6a2d13388ea6ea52267313cfeb881265a71be8e7801b811119a24deb7cc52956ec2bfd00b11e7b2e23cf3e8ee,0x4bdd290b549158c7b053d6c6bbfc87ad8f437e32fe620dc056a8e6556c9e79cf3fa93e9a3b1ccff572ec70c13b6963c748eddc2c7e21a84810820882c78cc720,0x981404841041500599f4733b8d35b60513e6e8f3132c1229d658a7527ecdbb657661167caecc22cf8d6a736475cd869dbdab9d10552381b433a6d81289d66a0,0x6bfeecd3f8fee0b02a21844082a0790a7fe399873fcce163706ee24ef302e61033406b4a8480f0df099666435bb5b85d006aa2ee49c2602809082082200baff4,0x3d50f41b7acddfecec524717bf071d4c94daa14c9c609b0ff7c78feb82ffd7a77f5c561c69530fea0753bff867fc5d017c06620eb28e006dd369befb26ece4b1,0x6c1eb583d6fc832aae32a2b9c460c923d891880e109ccbc1af95ba3c9e3c280d8469df182d581b035dfdcefe74aef88a0a02410820a81e52c3c9142d2ddffbd4,0xc99ff7511da9db4160d42408c1208410740ed73c480cb17626ba5eb1280261141404c2204191ebfa880261141404c2204190058b4f2e5da58c4bb546781cb6e5,0x129b3ecf976530e1d8e67df3b7a1d8896014b00bfa580715cad076f3482e6f01ded6c3d28301f537df9656d3638d8443de183ecede6dab46e0c658fabaad774c,0x1da6feb1cc523c825fb1fe5a7a0f900e7e380256edc6a9d2294df1a89de232d4fbc402b7ea4ca754aab8daad166bcaecf7d78395f97777bbbddd4d90f015aa3f,0xaac597d1bef8196c31cb37a018c28a635807452e975c26111ebfd7fd74957588cf119f99def8c20f4530f7730fb743c6951a54c3e2c0a609d65b6f41c8e4536a,0xf0db593bdfd3942ef4fe9e673b01a3f334fad7e51a71f5c537ed8075a07264e9daea8315d66fe96e9ee330a9ff99dd8ad0285c601747b1a8c29d86d504690896,0xd6b1bc23cdbd4275f1f2efa95b0596f96fad01f9e31c8e4a13d76a397ab41f211d3afa41ea4c725c6d55d12e312fc3c1d0f49c4b9bc0a17193a4ee1c68830f,0x555557d1949c2868671a570345c7f9cd708e2f84a7b094f696177bc52c0b02a12086082a2df37f52c1e88c65a3b795605402b9807d75e639e052f0e66ef595a1,0x3d7e4b90643c32ee0fda75f53f5fd0e2aa9af26bd64ef0172672f721e5aa7c74cd1ab2ab572a687eda82d9c52f46409412ac81f9e31c1ce3955ab95343d9caae,0x12a4bdcd0c8cfebc94fb3b91d5f506d9d73aa404a095640e6c193942c03148f2c530bd6797620b02a12086082a15502e5dc6ce4c1e3698b594]], by decide +kernel⟩
private theorem c86 : okE ⟨9,2,false,0⟩ (q30.take 2) := ⟨18, [[0xd925ece3da56ba9438e29c7cc218bd263503ee81fca574cc410e39220e0c2de6525e118652943659ffe5a6d5f40a5319a1c03b4d9ae992f6e3e0086b21a7e8e3,0x4f10acd2d0b5b1c8b1d1abf32dce163686e86877c227f492b33959c301280838d20b1adde09076b5b4c46719d8976f436842bbf373fb841a15c5a4d600a92777,0x2baefc0aee99a23a3b089ef9b639b3ef697d2e1daedd67c493cdfe19e37ffe087e72d1ac13359010ce33bd46ed4e21d445de2a4600bf9895d4821fcc5343507,0x1e04292490d6439e5c034894d91bfb06604c0981fbcb410346493ef646bf66ab2c7f75bdc595624bdea18589525bacf89033576dd4f3092ba9ecd5286f2f94ee,0xaed9de6cfb84c1204611022183221bf9c674c46436bd5ec86af74bbbc9d88ce5c19ce83044b585cf2b576affd5ad5c576e3b8342bfa4074b74fe1950a78adec,0xad4aad24355da92058131082104151810f78c8e47b8b391392c30178b90032a262563d7717738ade1bff20c7b90f640bdf11fa97bca3b15e79fdb812b609a474,0x232df384f66237cacc1889d17291bb604774a065a4cf7029566b8f80ff0afca5563297e617d970b52efa7f4f2d698befc1af6a4ea4814943c7016e97be45fee,0x7163e0f0a00b0282182410820c81e140737a9e4f8c0e189894f9aee1c16215ba3fe419defdebf08a1b335114666c8380308397279aa0f6380beb75abe6ef13e4,0x65a4c5c052ace91f8fc49c9de1bb859ea369be079e82c1202611042183230fcb60c2cda1509fb2e284bbb72d6db5e43686a04a5a777b727df423287a116febf,0xc3c624033722fc3db540337228151a3ffaad7b78058d51c19884f2d308d46b4620f86185ec1b4df3e98b7a6cc5520f59d534e677a97e0d7531e7746ebda8019a,0xb8cf64f23e6ddb38afd87a7e3e83bb6bd80a321da08be0ed5a543f67989948a299882e1aef31ede32dfcaab2dd54d908a2e47b45908a2867f6b731a2cf89f98f,0x8fa67e65933fb79c133ff4c10aa2944db3d1616da6160e19da306814703020777067423f21a1b063546a867088b4a87eedf593b6e3acbe78ee77cf4acf648d77,0x4f30cc30844bbda9d7b5a841b959ca4f1341b41146a7ece4ddf655c970fefaf6b761773c482c823d1fcbebd71755161a690aa30ed15119d8ad795e02d7abf559,0x73193af43bc644e7961408ebd2b56b04c12104104457a2dfe388d02fcadf8113e443f289923efc39861243b1822b502391b45f3ced52079a56ff9d5037c308cd,0x9369521cb55792273ee4a0f86a0145f60757a86bd436c3b68502b69ae1b0cc0b9c670e189184d43c90d31c1bf58e0df4bf5c3070355b664fd2701ed87c0e245b,0x5c5286e75bfd07db2d62dab602bba710314968b82b2604c5c805d7a37017c9b10776c6719c3341f2b1cc13c61ac2173beaed5c2e9902de73a47e3e78ea9f254f,0xa1489afc1609013048410c1904d601baab8159d21a1131cefc2508c22084305406604a1184410860a8e6c456827c19ed75f6a633b8f8fa379835beb5f2d4bfa8,0xebe6ac554aa80d4a9e03e2a95546bbc935aba755893d8d6ee375b81da11b3217563946a4f9c0a2b8ff6f93e15e5ba07f910982408c220c150a41304811844182,0x6d34fbf3da74ff897f34aa4a6954970c02c1a8481104208320606d4a2a1880153b93a13a1e41a05298c1aff1b43e42d2b0e34430e3442bbfc8927d55dfe41e7b,0xc1a81da4f6d03d9f2e9e606fabfc4adb07c02cca67a467f08fd20b9a4f6d03d9f2e9e659fc4adb07c02cca67a462e68dfa120a8886232dcd65a3ba9a474d239,0x2224187a6c15076d0300deddce01b5ffcbed68679430bc087dc8720ec61d893edebc75250f36f1f48e42a34261bdaabe6138e52404bfd01e923f5af1ddc0eba8,0x8e9774a59dcb5994860f7294eb7fd3b3ad35fec6ceb4eb62079d4f58afa196d3bce12d9bae0d95c3e549e156540843c40a00405924f1873ba0eb40e7d1da4f43,0x9548e0d158e38d5bbf40a141faa8480eb1f16ed6be9b773cc4b25c1ee664b0ccca53437ebe6649d132ab6571bfef72d00a821fe71b5f4dad3b435a4d93b309b4,0xe7f16b69bb638d319a6a45100a489bf9778ae1cfc3aedaa4d4766818d1fb52128281182420820c805afc6058ff3dfdd4655783e55170b9f3b7e9a93ccd46a55a,0x901d63ecff4bb7f9afe529bf31778d1573125b19d87b8160d42408c220441074324f7bb87bbec00a499e33ca97310c15455cc4973b8a83dcc93dfe00b6c0524c,0xd80a4a9d58aa514ddbb9efb5dfa706cb66c6ae10d6074328650ce0aa194b2925949992c9266033605656c6f803b26819e4ffe3d8dc05170e1db9d36ef7018429,0xa6fddce693550aaafe7a14db0c46559f0175ac52d14f7f8be601b636c6ddf1d4e753e3d40781dcbbbeb2fc235a9e7bd492ea546451a3d355a29c4cea38a38c7a,0xa93df87634d618b79dd8d3542b9eef0b0d5c17c69b736edd7706c0a8282184208322b3d67acfaee1e7d3f1e40a289eb02b0b3008c6a261b3ed252a82fbe70542,0xe99fc2338aba630171d4354a86de9ab36d7b8f29a743a6b0581410c2104151d44af95fbfb87ca1b721973ae7b2a5f3ada5b4ae7063f67e9a54d95846883541f0,0x4c10442e75ce07e71eeaa1304819842082a38b380452d3d7c31616d2d1db9246af9ca82364a445090230481104190867c4ac9e62869be2557e0f9a537defb081,0xf836c658f5525ce35e60c2e0e41a30b838bb31627ce21bb3122f76ace39808ac4c10169e35014653c0401e27d434d50caaefe7753547bc5ba1af22b9c6118240,0x30e9a524189b8be31752eb881962cf04e066fad9be028c664e5dc201cfef73c359cc4528a948b286dc5a3b5eb5b47c0297e78f7ee3bf1ef1defdc051d6314b00,0xa19e090abca8a7cd4794d5d69db1e7c97585feeef3f0d5c18ba975c5240a8481988410820c8f092618b6102896614131081104110098840882088e0b31e8cd54,0xec3cd07f4d0a27c6830831d32574c71e416b680c7c18d1c471f3c1d856c8147137f357f55f8945c31eb0e8cf5f7a6ae22588b88edf1746c16c39bf5eee9f81d,0x244e9dd35ce1dae5ae463da5e0357432f25e1f3d08df8cd05af26974d0b6e0e7cfb0583505023048410c1d12f29e163ef8ea8a95a1304809844182a0b0a9466c,0x57e05180c9e08054fd532cc6a9c1531f076d5345e7a439b42f32d48994b7257062ea5d719780a84819042082a0f6e5e57a86bc0a319852f705c05472a41be0c2,0xf8019146f033be5b9d54380fb3b2005104e1c0e6d8c6bc139fbbf45fd2cfbe8f094230c821041512b9c841e1078f3e24317786ca19802fefb9304c58bd53ddec,0x481982410820e8c1deff60e418a3bd5dec64e098250903308410642a101fc73b560561f08d9e841076bc9df51dfb66555fbf69ab614df12b2a5fca4b9ff924b9,0x444c0e7ab82bf6a181cb8f7739a5f33f2fb7a19e50c465a9a25a090230883104150b4a822f922784a1204619020a8af557d7ee9ac7cb99869f30a241da84c128,0xee98c3c7f19a847ec3af45e26aa861cb5ca34d50ad73b297f295edd7069b736ed9b9054240cc21041509853736242c014633d65eb0b80a8d70905058be4a5286,0x95f2b8320f369fdfefce6081b090c87a9f5c12e56ae2552a0f2fd72b6898fc9538c729fd379ca72008014cb636943275b30030098450504304811041d080a020,0x3c19555b64c17c6338c50378be2fb4281bfd3a10adb36cbdf004b6675f039861075bc386b9360160d41404c4208430744dcd0e2fe5476b9cbe96431c59fec0b9,0xe08e306a82b8455056dc77409423088110c150a3f00f1fe5d9daa353856572e109bc6b62137fd810ad677bf4ff7ce4d803a80716105ea23d0b6de3c34d066a52,0x5b64c21f4fc6ea7b967fff53dcb5a1dcffdcbdaf6529d0104bca64585dc822f45f645dc60ca0a8880982410820c8c498b84f6d0d6c3030ffb61b2bf24821c837,0x898b6ad9a52a3f500b0070d2a50444b65b5b36c814493de51141408c2204410647b8da20d581b92d86263dbfed86dabea37020723038507f68dd4c4c4fca8c68,0x1eff7f89554244c7cf77]], by decide +kernel⟩
private theorem c87 : okE ⟨9,2,false,0⟩ (q31.take 1) := ⟨11, [[0x26d3fd408acd75ae85094140cc42084106430b0921e22e7d403bdaf6a2e8162ef1bdad3bd7160e03be960edb76c8763a1df06ffe521a23492cc8646e51ad03c3,0x177036bcb5f5c40581df4b6440088da06fa80a0242af88cff3396c64c161fa671e1fa49d7501245bb36ae13190cb40faddc96b9addcfcbd2484a4dfa57905643,0xa567f0143af28b3c3349d9305c2355f1b32020cabd83295c7b5de1be784835de6fa95d373cba9ad7d1e16c636d88dddaeb5d0a7be8190fb5173ea01d820ba3ea,0xcfee1775517755eaf9d0adbf744576d739b76c831521c521bf38f4954831fb3541847efe590bc254293fd7bb9f2e42df90d56ff5971ae5731a78df5c379a6878,0xde779781628cede30db1b765959fb2f7a197902360d22d62b8638d2ad2fb49f4d0a72e770930b32937973b85cda879212ad58b3bec9b7795ab4dc649f24e3bd5,0xd1597769e249e68720d6946c41bbe0323766ce3ab2f4604684e7174bbce57dc78bf4236d674925789a404694c569a4f0254cc87aed4f04f3ba95def8f456b66c,0xb60ea2d88bc9d4b1bcc09be6d85ea6f28dffe83640a2e8ed7d405ebc8ddb5b1fd4b26665d45772e5378ceda537fc5d9014d934df8a8ad456f937f9984b9c7c53,0xbf004c228480904208323105a2a762712590ba8cd8053e5958f762c3b08e30840d09c6a056d912922627d3d4dde22d6283837ffd0bb7a23afb183c3a0d8163a8,0xbd75c6bae57ee1b02a1208609082083a0a1efe49f5575aeff2576e9a267d53da3ab129e07c34c9ea8a2cd2aa410b6741384099081211dbb25c838d757e320c92,0x36db1bae58f8385e3d4ee2179d35587355f07f8e03b5b34df8a8ad456f937f9be4b9c7c5307d65dda7892799ef835a4f3b06a2ccedddfcb68ea56057bcc5657f,0xeec5877f5c09240d09c6a056d9129226278514ddffd6b141dd17d7fa176f4475f63078741b1bae7ae60570db0d875cd359eb5ea0e11f413782d483b5f5017822,0xd469f5575aebf93f79f534ca63ea5d29781a32327a9fbb34aa9051aace820c6ce2ba5442257d63567e40a696be9e697834c406de0ec4e24b217519b00a7cb2b1,0xd5bb43cf8fa7c0a289eb02b3966011df4957c395a4a5505f7ca16010a9b01ccd9dd10dd4d6be8536c3119566a2ccedddfcbeefcac0af798acaed8834ffde2635,0xd64eb27d71dd44af95fbfa1b0481182088ca8844880a364b9d65f006063f67ea80925611a20fc4f24badc933246651d9199251e8b05a215c17e2136e6ddb43d3,0xa0b698d7bfe1bbffc56b52b8e5927f36be9b1cc52919a2624f61b30f30fca4b5a61fd21671fd2cc2ebdc8b1b630d8a06b4ac800dedd82b24b321691f5ff7b923,0xe33ed9d57205675b2b48cc34baecc03ad66f18c7c605fb671f5d69c03809ee313e0e9118140cc220841064780460501308821041902304a0a06611042083a0bb,0xf62ee05658e52ad344ce39c9fabab7a9e710e9087fd2108d10c7a2e2380922ec417983bda5bdd380c3b7b1def7426094140cc42084107435d091826b22d8c49d,0x501310811041d07cf79f27c9f297443c6089ecbf2763cd596920c090e72c418381bbb4e9094535afb1333aa4503150123302ddb182dd8ddaeb4d0272d7a395a,0xd5b3b010059c399fab26226223e31e31dae973a6e195497f5dd91ab08015365476107d702df83f7eb8460541404c42044107408c0a8280988408820e8ef11815,0x8dacdad5d4f58f5abdd57582cd606a04fdbf90de872b719ee338ca2927cf3b3ee9181436204eb412a79df7df5d9e7afed76201ffe8a163fcc4d0bb575f04fbaa,0x77d2bdabeb926f29ac4d60eef29ee4f727b98cfae034dc710f1863657ec8525d38faee8a6b07be700e07a130680984410820c8034cc6071e8efa5b40546213b4,0xed46ef7bef5c7ae572da1e215c8826ff75f54f91fdd7940b219a4997edd88ae1c73cbfece9fb3a7d6ae099fb18dcfb3217fe41fe172441ff13c6318762b22488,0x4cf629440bab8d695900985ff457e34cdbcef38a17bce32ef3009c93c03030543b4819bd66be20b48232cc97ff7fff7fb9c183d18e10992b8992bff07ffff6fd,0xf678e9215a5b0149135ef086effe3c8463fc319936b9801b59937ff4e8a1deae7f72402fab88c128280982410820e8f45ddfb85d9fc4ce50cfadc0ed6cd37c8c,0xfd2108bac8b7312778ce5b3087b6ceff495f677d96757f65b3abc577d3aea200b0482182410820c89f54faa200b0482182410820c80582410c12084106428048,0x3d5d5bd4f3e2394842127]], by decide +kernel⟩
private theorem c88 : okE ⟨9,2,false,0⟩ (q32.take 1) := ⟨21, [[0xd27feb813fb5d7c4ace291d5e65a3375cecf216011cb37a50febe87e3213dbaae2b1bad989cea0beeeb2e738843a03ff4995ad256be8cb9d0dec0aa651941183,0x99019aca6950e50bcdfe8b37fe4a21095a14301c399f1010bb49d3781fb1aadbaaa47d57158ae9496418ff8a9a07ec8d99113fa31d44fff86e347a076b30e67,0xf322892052398706b739c910daa37a8ff37c0444d00274d395f900c057f2bb21923b0657654e5a03eee7efe4fc8858120860902088a6ad62918d637a25be7cdb,0x6463ab8d944183cb82ac61cac643b2b75d295ba496ee92217cd82b3e9e1b7cc85191a1c8e568ab931cf2ff0b604f3f4f1a0595759e9f88c8097a7f45a01d82de,0xe2212978e9a4f2af9071b74ba7d4b8ebd404a4c75ef49dea91c5d139fba04d33fd0b23d1e8b39a693cabe41f6a32ed7d518a4123c812f216246eb17485cab12,0x4f463aa52d06c0d1e81819c83b4c95accacf39e760d36564f7d6f136830573e9749dd982ffa1646f7227c666cdeefb6248e91ed2e9b4b3b091bf21396b1dbe13,0xa2fe1c394c3a492146a8b47195f91e9feb8a8340a1d1817af8d02c7d40ff30f2c1e041981102b5dcc1603f5e05e2058d402f158ae98965fcb4bf640fd91e5789,0x160941404c4208410745f23251927bdf1efe08751ef7e29a782fec966b3f0aca4647d71f52ae754648a056ac57c9d931b662b18450901304110107f96400bf03,0x52c276c0a37d94dbb27a1d20215dcc4d9367035545b335cbba2ebd81c0b31df10ee8c7543bd1b0346b07200b0280988410820c84d82c0a02621042083237c1c8,0x36fd26f5df0805305db470ba4a6558db07195026a4ac806b26dfa63129b2c5729ab764e56c675aac1e4ae25ab125ef54c77bd25a3f2f2e6c3debe6901cb8037b,0xa36f79299e06aed5f79ab05bbe6ed497d115576435a015aed88cda405d0bbcef2259c4b3b5719a1306811042082a05d593840803f55a5439a21ffbd05a57d185,0x544304811041d094afb7476b0e0b444f71e0f784dedda92e43b5fd90f06c57f65399dec8699ded94e97d0815573eff420555fecd733f05a027977dbc94c4d65,0xf7c9b62530cbdb83be865fef4c76807262282d7c3c771ff19ff6c0056fce12d4f884e1302a0a08609020e832f11c260544304811041d012991171adf32f11c26,0x9020e832fabe971adf32f070dedf6e8ed4c92d40a87ce3766537f6c5d2dce95b8d2d6f94cb5b98fee65e3299f8fee65e32e54768fd40b5f0c2faae97d534b5b,0x96b02747d5a56ac22a11581582413733b51142404c10440ca4efe5b036568d06a3497e79cd13518e6d5027d6a781f5047adb8bb35047811e3ef84e1302a0a086,0x36f990a3234391cad14376335f9fb7bf4b7bbe1cb7cdf8e4390e4407bc597b80232ade317aa8e41acd8ac620d6074c1fcbbccc80f7f18195331c7b3679a8855b,0xd4cfa699fe8591e8f459cd349e51060fb51976bea8c52091e409790b123758ba42e55893231d5c6ca20c1e5c3cc30e56321d95a552b7492ddd2442f9b0f3fd3c,0xb9f49d65bbb305ff42c8dee44f8ca454432bf7880c21bf9980bb784eb54ffc8db1b762dee826a93a693ca20c1c6dd2e9f52e3af5b2f5498ebdeb2f548e0729cf,0xd7bd79cdb58c45e01ab00d1d56cd5f4b590c6fcbf837d87bb220ed45e6218818cc26d213ab21cae0f25f3968a4271da64ad665679cf3b069b2b27beb789b466e,0xdeafda8f171a2c8e8d36c23ede01b1d6366596c22f638ace1bca4160543408c42041901b8b86e0b02a0a04621022083a2180bbd96584c27d1a1407cdb58cd79c,0x3e9ab34dd76d6f7e68f37bcada5b1afb70582508c120843064752caabe24f0582508c220843064595b50176bd5ca33c1df66f36014b009be5b24b02e9c1d83b8,0xf6d5b1ea3fdc2e21a85afa05b326bd6769502c8512a2816428b1146d4c1fff531807b1b2ffb680781ded9e37309992923a23d17507d67c4a192907a603bc6979,0xdf6e004c1282620820a80982504c4104151c68165304c128480982420820e8c1d83b0714de041fe041f4e071a19e76eabd73efbd37cd94ce9de9479f8b243459,0x1061245a3e1c83092282e1304a110620832083483483771e7ce1de1deab0f93e458d59e540b2b21a410c49996939502c6bd5ec516f81a21df5e8b3226c34edcd,0x3463ea7f034e1636a695591159c57e250cde613f5039fa1f9b43cdb4db0960160541404c22104107463720503f5ec9d7980cd54fa2fa1d90b19724c0c8a5058a,0xa3441fb67e316eddf36dd85ad16282c50081609023048210c1904286114261142404c5208430740104c1286410820a82784c128480986410820e83c7ecfe0746,0xc1cb34c49ef2e6f3759a3a588213458b3ded5c1104268b1760f2e0edf62297e87e1846cde6eca2c694dba1916b241d95e3bb95c834a05f9db67b39e8f450713c,0x964e7b28dc43fc10f8cbd743704c22084105431d8c7631d96f3702e0b02a1202611082184218eb9c62ac18dd6ec8260942408c2204430740f2123d4e244ec1e5,0x46ea2e0901310410440b943f18b5755bcb870e33d4c357fa9b937fa9bd2bd53f5ea0581505013048610c1d15eab0415f6759c055e1304a1202609042183a09fd,0x8ba55410fd02f8218e4736e4b70a596ce09de340f8b6283edf158ae9f7acbbdfb80226b33c786ee8c75537da69b7083c91b6f034ccbe560b5f60b5fb49d3d85a,0x820c8f1934bdcd8c8b39038b76e8db4f065f46124a281557aeca7a94aee5596edaecfb38af1ea084928a2ca8ccec09f653955bd02eaf15f1b4ec7a52a569c5a,0xf372006d026a4a60b3e6520e7dd50f9849f3d2b03696d27c8146931e2aaa6e34dbf1e2454232e8630252d77e5254fa1c8399c93c6ab192547b5240b02a0a0841,0x2b5de0efd9f44653183df13774b9aa56f89942a23ae91a4b3f3075d34bc967f00b31c32afea66f7481540499bf21ed3201075f3eeea005aa0002a0cf0c5f4064,0xfdb0d826922280b1436b564c9d2f03d3234541e5d23d2ab7456204865d0a11ca0fc4a5a5a56d24017ff7a50afd9c2436afb7cae34c9b9fe395eca121f010e40,0x832aff9037eebd5594b383f4d93f0a23deda0717ed6d6e52ac55825981fcadf819bf12a4350a007f17c255584a2e03ebc12b19914b391b27ef6641953cf1aa08,0x2e3ba5e3b233fc5abf4bc76780e1e387ba52d416ef9a5fc7a228b5b21b72919b7e0de2e919c2847a11e3878810983408c21041502eac9c204018e9d50e6886d9,0x9822083a2855dba2702d113aa9c1ef09c952fe26fed7f4df7f977f65381d9ec8681d9ed94f37aae0498f521aab81263c9bd447098150901308811042100b404d,0xaa9c37058250d02308821042101b82c1282811842083a1b7db7f1e13842371a571eb88e1302a2202408820e8d2ce5c3d711c260544404811041d02384c0a8880,0x11c2609013044106402d7c3221b82c0a04611042083a3840dc160502308821041d0d2e25da5406f0f3d76e0eb80f5fde976e11c261101304811041d00b5f0f5e,0xa74ab815e7d4e953a5548695c7aea5c2170f5e68c30322db42aedda1e4181914150f9c6ea87cdf2fa5b9c2371a5c7c3ed6e0c329ebce7e7b0c329ebce7ec776e,0xd12d4953bf5737c799bae776023654e1a9cb3f0a33275af5f95c358264f6ca9c28896b95e64caf1ddb0211fa0f0df1cde42f926cfc0f568e04fca4ad77c0be2,0xad19f9a5fefa3ba50ea77e95de2c07bbc58acaf1765292cfc35011ef2c84945f50f9765fd25579bc5b5d2776cae2304a1182408820c823642e1d7a0a33e60ecb,0x38195650a84e1302a2202608820e80502c721b55ffb5852484560d1954b4018803d70acd48ad28d3b3d70acd48a7cb03b75af19c0b342283510309f887bcb211,0x13044107438195650a84e0a888098220832013ff1c67f8ce13fdab312d571d29777eb96540ece4bf613b3d6c90d1a277f381bdb89c338109c15110130441064,0xed342ce957fa24e1492116e95e314b4018803d7ccfda51a767af99f90b03b75aaf0fd40c900fa5f4911aa299cfd96e59b808689dfce06f6e270ce04270581511,0x6ae6a67fab80966076c1f60dee92d8478260d45410c210c190698479fcd3d2857b0270bee121302821842182a1f1c6fb9e550d913c3dfd19a5e9954c30bac8cd,0x42114793b0f5c4711815090230481104210b53b7476e15c2711823044105404e2304809022083201a88184fc43cdfb50194a03b7b04a76fb2e91444a67d99e69,0xaa350a9e3ff827098151101204410747f4ab17384e2302a2202408820e80502c60b86c11042082a2159b575e967b7832a94768653b0f5c471181509023048110,0x2408820c8fe9562e709c260544404811041d009ff8e33fc6709feaa7c760294fd2830dbc261141408c220441074654d109a2f2457282760eb2ed8350aed5fed,0xa2ed595b256cd2cf74a963d4a3b4329d87ae659e8f42a7ae659c432322b7476e15c73f3f5032403e97dbcfcce15ca2dc907f746a15dabfdb546a1534c1382a22,0xe2f582cb3a2bf369782c2c777f3240d096606b84a0c48723562bd67d6c5b4d51312ec625d968c71ffe488622b926353d29184790e06cf054b180a468c5148d14,0xf551b107f9f49e79e9aaada66d14e36c03a69f7b3af2fd34b80a8c4fb218cf674dc656c1f05f5a25bdd2781af08604eac0479efd652535686c12535694f7609c,0x72f730314ecb82d0635f1ac710047521ad2b8f8ab25c0b0481984410820c82ac55bd7e1db1eaba68f4c48181b5eb205224717e9946a67ea48acb05221602f363,0x8b5a4916b597cdcc381ddc0ef64d1049d4ee28186af8e3d7e052f8d66ec1d9f67ff8521b1cd4dac2c9ef17cb92d67d122ce22f8046008e3888c52d1abb576aef,0xd73a5afae572b8e21db1356e29cf5c59d4375b06e9a716d7524cc399f49f14fa5abbcd78b52d7a5713a7153ad06640720a8638fd4a6379b08e404fac72cddcdf,0xf9f6102c80a6d5963af597aebc04e2224eb8ba7f1d9c760168b674fe369885de9412e59a259e8f479745c3718f9534b779aeb5e0fe88590bf2d6bb927afa1fd7,0x9215818d49e9670879a93a9240815fb3c6a2d4b52d4460504304810546bd3274ae268ab4560630ec3e6d84bf03570345217e0590227b62fe5d992943dd3f5d2,0x110e675e4ab5f290f5f6c877a45a44b8b4897385a8c5ae06b888b23dc4d5f5e6afc699ce93af1c3c50f0145535f1dc6995788e66606e06fa685fa]], by decide +kernel⟩
private theorem c89 : okE ⟨9,2,false,0⟩ (q33.take 1) := ⟨17, [[0xe7d87ee5948db96c9c1f2541b282b2bba9cb03cee7955aee5dcb87764fbb957bf94a3a9ca4b89d355aca523428cc91e6b6e91829155278d24b3f53ce01824a53,0x771740ce49b39b60fb1b291cc3a2c685fab9fafa59ed7d7659773fdb27eb41cf48f3b7eb414fb405c0ce51a45549e93f8044f8e359ca7c0ce41f812caf523da0,0xd64119f2a9bbf5ff5f2a2163a9ea5b81bfe327a90593f78deafd31271897513644be5d5372f83a1eceaa058b02b847576f87ceab6c86cbdb65e97923c4986160,0x5c3bb27ddcabdfca51695aa5c4e9aad652906646648f35b748c148aa93c1a659faa35c0e11e42b5ff67ad7fe4a1c193020456be92875ec10b3e5fdcba5d64292,0x958801486ebc95babbf3ad80ac79df0d5bf2782d7c3f025958d5e82c1204610860a8f6c860982404c210c150e7d959b6839f13a5b4da16292819e83caad772ee,0xc054ad39688f82d80afa1d5dba8358d49b93c6a7b656071e9494e7133941d8826ed36736f458d948e61d16340875ce7310bb5982cfc5319c063940a832b27b1f,0xe4adc92d1b23f04358fb3d6a264a1c18fb26e2b4c4943b6ebfbfafef87ec7f8c4a7183fd484e325f41f4102b1e64f4f95264bf57e9c361b8d51365c693d6a75b,0xf12941c8396a52228881182408820c809de673df06c7627b4df4a6e34df69b8d3572b11e4ad11b3256e4bbd0728bda4b748158c4dda9b9f52c98d60da801f911,0x8821041516901a1e35a7146228d4e7f79537c4fafac3cdae1a89de4a8d4fbc400a4596a12b44f16b2a713fb1f4e02342fe9dc6fd9d5c78afc970220e481b1e3,0xc5c249f21140675e253f5f4d359f1e5355397d5337d70f7b6b2e1ef2eaa12eb642b3b645314def25f80460903308821041905308c128481984410820e811813,0xb03ec9c6079ad93d90ace80fec794c537a0736cd2e6339081b52cb19688bafee2defee4583577642b3a9d45db48f745f0ec103e9c4f69a0b40cc0fff08d35170,0x7d1f0c0e94398331f246eeb255ce01b49e94d984cfa0dcc0e4bde46cfdeb38b5671600da361bf522c692e75d3a12039d03ee060673cf241724b2707b31175378,0x7116d630e17ef871b2974e38747bc7665fb1a9db5462c78ab2f7bdef7bdec7a44609013084105410af4d90b23636db37bd7bd69792559c7536fea3ef26e4bc65,0xe05f1d9c0a7706a7597bdef7bdef63d283c31fc6f48c82ce48f5a4a6913c3753d32d3ded56880fccc137ac0cc75b651ca12ae4e74dcdf86e31f887ff921c8e7e,0xd09d0f1b53f1564fdd7eee2c02304809844082a1d5300b2ae3efd0372d0054c3f74deb2155d81c6299442284609020881c11c10381849a651090fff70c6709c4,0x59581b02c314e754a1b21646079acfb27fd8ae86c0d57b2155dbb26517e6d17f2a651be8e7f877cff7e03dfeaaa4badd25fa45554d114230482104151df32838,0xe2cc80ed60a5d8053bd2f4b8bac855779acc5328ba1e873582f2b4ca2211cfd780387784aef278257793cc6a5d6e9151231b4d54490ecd64ca0e342743c6ca85,0x9df936082fd97b45d9d015b2c468519daa42b0fd1844e7c3bf97c04ef74fac975ba4bdd23eb536f749a765b32838d09d0f18fb8ab2a5e97a5e97c76ffc55d56d,0xe27c4ac93d208a220460902208320763a9813abdad826ab357e2625e8b4f7a549e78f278d9dcb842b27eae0d0ed72b835d949580a132a4d20566187e672e929a,0x202408820c82cfde95fa57e95fa540a64186faabe27c4ac549f0dcb155a173aa7ee4be70e8804737b57b5a70162a526563c9491e6fe988e98b77c902c446889f,0xe8f13764ba47036706bde70fff1bbf35958f3195db8c94d59513658ac6948b8c818f01548e510a8f5c4a8bf71b3721c54a5a95b284d8793e130984fd2a1308a1,0xbafc5c96180162838ea2744bd6c7aac81c533c94457e71081d053f1f38843590cc386a1cb15593134d027494d0279a18f1f4eb0364365fdd4b77e8c9e0c1d4c5,0x657d18c964a1cc1ffeb1e2990f153a641dc5304c228880982408320261144404c1204190a26cb158d2907df255f50d3e230ef1ebfdbfb0a378bd95b36eb3f892,0x822f6a2c665ca9601f276c7449d17d17972ac6eee8ab241e83d07a0fb7a4460901208410546772fd3642c8d8d99cbfaa0fcee0ec1cf5203baaae3e7507eaa604,0x72f42bf1e53566fc88f2da9ace56441519ce611637ec9c8ade56e2ba54a6130909cda4f9a5fb3f4ad880f999c3a9b6d4dbf959a52b34af795907aa55b0d2a1cf,0x3a3e8b35eaae53c5cab1a5e0ab2b03607b2d3b3b9702b216460691bb3e4884ec21d0e2b1ba1aaed328d7599f2bbfce93c080f609cad82b4acac0f969fed814ae,0xa9df936082fd97b45d9d015c468509daa4250fd17eae7f9fb1ec8c5e1bd1f459bf497e246b95e9956eeaca947cbab209cda72e07eccd23056421df98ba7d6f81,0x4408972e36d5ed69c058a949958f252479bfa623a63e84056a8d113fc4f89592788a22046090220832076399813abdad826ab3e262583e1520566187e672e929,0x544d962b1a522e02a91ca2121eb895166ff71b2bc17ad95369d606121dc1308a1202408820c82cfd0b3fd2a052f8c37d55f13e2562a4f58aad0b9d33f725f387,0x12539d9fe3e710813a19a6e58d82c556b37e1c1ac921c1ad6071b0387b2d6ab2fcdafd3bc1d369781dd8efa1e25c0cfb1af8143ffc6efcd6563cc6576e325356,0x2b18d7d5a6574fd6476325fe769dc6820b93f53aab4afa824eb3f543d2532d70dd97ebdbc47742e645c1ff0296c69f5bf84dc75652ced7221b02aeb207d74c84,0x626f077127c56af0d3e230ef1ebfdbfb65c51bc5ecad9b759fc495d7e2e4b0c00adc1c7513a25eb606c3d5640fa99c953eb7f03b1d43ab262758b910a6fb737e,0x49f21d91a645ed458ccb952c03e4ed8e8e1f2feb97f541f9dc1d839ea4077555c7cea0fd553e195fe6325928cc07fe4b8f10f14cb5cc864a75594d329cb2f059,0xb2a3c26120c824ddb70cd5b8e88ee267ac861f63fff41e1d190824391a59fe119bd5f4389a45019b4a18dc066ddf2fce919b5bbe4816243a6f8994a0e41cb529,0x8a8380f9923bbaf782fe641efc0f7cf4a2b85f17e8e2fe1e8e970d32cb6129aadb082147320a1c160d41404c42084307450f3722fe5476b95ce5f9bd58dc59ed,0x199214382c1a8280984420860e8a1e6e6b86fef17ed1dcdd58c1304811824182a3db2a3de6037a93496fc81e8918e5af6bbf217c5f5905f980b21be604c0e196,0xa8803469601a22c1d6f2bebca12787bf03bff92e1178febc6eabccf149b709423088110c15092b9631372eab1bfbaef943d0ef697cd3d2dfdb0905a0a6a3f2d7,0x238d0368073fb8273b98c3de2fd2a6de5d91729ce2b7d781f15b6b5e07082126625461d17e3e521d1b7e50e08206634b2c14b949e0a45c321eb95cdc57137b8c,0x230441064015933f049410e21bbcc0e4f5329902c6a619fee78a3e6dd90d2b3522aa8d5a3a48460908208220e86ae921284609082082a15504c1284619082083,0xeb0864a4593b1f5fdf42540ac99bb9eb5580b41ff48e08748cfd3b0072bab23da2494917fbe84af870f23f8ba2ce33e8b7d25167f87a4ec7d0066e4509c46090,0x8a1384c1204610860c809c2408c220c1512762d230894419dc405704fd2c7d7570b09c160941310811041d1d19fc3870f4f161384a0988408820c819f5d19d27,0x4105412e06940f12627e56c72b656b2ed7f68ef1ea5c0ffea5f8e05f05fdf84b99c0702cf2df661c3eb3cfc270582504c2208430747b4f3c387268b152520c18,0x8a847b9aa510e56cad6434ca17b7603bc0eed0fbe05c16ec260941310]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c90 : okE ⟨9,2,false,0⟩ (q34.take 1) := ⟨10, [[0x28090f3e234b6cfd72dd33279ef7c540093ffcdbfd2108bb772e312778cfb6755c8159d9becda9824fabaecc03ad666db4878f7f88c08c456635a9651a9e683,0xcca4a9aabac4f5832ae75f829bd3f7539462540d4ba668991175db1d51979d930c42dddd749990bff9f7255c951d822c9cd6bd64c481692218d9113ea3681bea,0x9c56b9f24c4fa18f93e7a2b54d05e047ece4e852bd2fe02ff5d8fb18a9f5ddf58f9c62c65a7013dc700e024d60b6c8f240ba40f1ed4a5c5461f3bb7f7a6eb4a1,0xf07bd876fb5d2b001a0e565e657a1a6e0ad6ab402278863d6c17189f77fd7da377960f798ece8259d6759d3f5e77bd17971f095f5df5c1988917bcb6c09412ad,0xe34b1038c47027ebb5ac8ebebbbe953817592dde5358fade77948076067c0f04cfd9d3fe8bcb827f6d6ada9fe95c0cf51920b818ee25a43782274a86c409d6c1,0xb96f8c78c24fdd7d56ffbcfdb4f8b1e331c992a64a90ae02439e5ff6757d9c2e5b602a0a0262102208323bcb6cfaeeffaefaefae4b9174ef3d22eb045dde7a4c,0xbe904de31b6cc617fe46e20cdbce32eae65ba4f0747c12b195fe7690337acd7c41690520b325ffdfffdfdefff07c68709a20bd76a6252e6441edb51fbded3eb6,0x56d9c05e96de8baecd921a9d16f18ae572212361beb86ffde87a7a7f0143af28b3d93d912334efbd97df1df4957c3965305e1621601eff09b01ccd9dd9e5d4d6,0x6975d98075accb4090f1e46a093fec6ab54a31abe8d10bc6f766bf5ccc2c208557632c402950a560b058f09ddd225c10d82408c210415005805304c6db61f89e,0xe470185de2c26094140cc4208410744804c128281984410820e863bb119b08c128281984410820e890dbd8ecf7dee829e235b35c624ef19f6ceab902b3b37d98,0xd011b1aa3808ed4ae39649bddbb95fa39247b328092570dfcf956d8a27499b730e61d2c02ebdc816113226647eb96e9993cf7b887e6db27fa421c6216be61c01,0x29f2cac7bb161d84718426684e3502b6c89491313ef5a6ef116824e283837ffd0bb7a23afb0e837d73d7302b86d86db9869acf5ab30e11ea1bc654c1dafa80b,0x9733bd1b3966cc21d988ea5265b763c06e1853e69552085b3a082ff08132102423b764b9071aeafc6419257e009845090120841064620b458ec43692c85d466c,0xbb25b1de03a8833a8965d9cb94db7d2f62cea477f559015733213f3e0f0fdd4af15014069d159bdcd2f124f3449c637166aaa7eaaa784e8dba6d2f45df45db48,0xc0924cd09c6a056d9129226278ff4ddffd6824e283ba2faff42ede88ebec3a0df5cf5cc0ae1b61b0eb9a6b3d6bd41c23d43782d183b5f501773236353d2919af,0xde83c4b3667d2e641fd4a4cb6ec780dc0947cd2aa4146ab3a0831b38ae9510895f58d59f9029a5afa79a5e0d3101a883b10da4b217519b00a7cb2b1eec5877f5,0xb4a6f7897b16aaeba6d28b19b8edec771633771e14810c84fcf83c3fbf95e2a0280d20facdee697892799f7e31b8b35553f5553c2746dd3697a2efa2eda44b99,0xd2ad2f952970bfe83ae8b883dd31ddc7ad57a5dcf78a6e9f784604c2104111aa81a3730cc44034e3b8ad4d290cff4fe534a4d71e49694f101da7b0af7918997a,0xb3681bea028092a91a94a780810c9c8dfa41a4835de912fae47c34b63437c57ee9ba7bf7602314b01a7791b636e390567d3c769db1e7f0482f795df907ab2140,0x35d08fbe784835de6fa95d3621ba9ad7d0cf286232d4ddcf39e72ae1284809082082a340cad8255cd2143b04a5f55a5c97afc93fa2e8162ecfd88cec0d5c0ec5,0x7c1bff94868836ad321564f66c3f92112ae121f2cdf76ecc866fd1eadfeaf09eb98cdb9b76d0f14ad6ed0f3e3e9f028c67aff95eb80a8d99010655ec194da1a8,0x2e42bd219e130cfaf33d5eaf33d68121ba46a50024ffb5d6ba14250503310821041905ee6c87da8b143bdacaa05b880bed7abfa2ee0e1767fa53389720076567,0x2c50ed7d0fdc43ea710faabf24fe8ba058bb3fd299c4013b64da06fa80a0242af883455351908b76e89d5bddd1d5f5bdd7ee74c1f596d655498c865a07d641da,0x35d6ba14f74cfb21e2]], by decide +kernel⟩
private theorem c91 : okE ⟨9,2,false,0⟩ (q36.take 17) := ⟨22, [[0xad3099fdd4bc16cf983dec3c12eeab21159121a4972d0d2bf68695f9a52b3c8328c328b86493a82c91b26575fbeaefddd30295d5cef16053c4c6db61d781e163,0x519f772e01d0583510c1208410645377a6fb1655a69b6c5bcc5c75afea029be72b52df873eb21159121a4972d0d2bf68695f9a52bb420e7555a5c5ba5ba2e980,0x18248facac64c1277d520ef7fb38593d631ebbe6517ce4ec2f6b230be7e5e3dc49dba4a699627b8c6c13e062eacf104c33cbb5bab27d84fcacd2f4f3ec8693b,0x3c7e85614660cc4ad7b07e5dcdf9944b384c1a8a8210421832136259ded37bce0003bcef3628484c0a08410860a80b621ac56bfaacbf943430190ac875850ffc,0x2e3fbfbedd5bfd22388c0a04608820c805a1c615b802a96a02a8169ae527eddeddc6574ae18c988a30911171f6ec38c64c4518c8c8a2929532f08c8c8bcc905c,0xcbc1c270981410c12044107456f8d1da990271181410c1204410740283f31ac435f73621ac4808a7e6fc3d9b6543705824084105459b3700bc7f723b33c25322,0x27b53a08f53a36aafa094ca8a058a8f93f602b685b055a020a73cc281f18e47304ad520b079ec314e2f257a4ed0cb87eddeddf49194653efcae32fab2d71a74,0x4e0f2414839a258b0896b226ed83fd1ef5a59041d6186b117b59373f25f5f5c6536c265b0c0af27fc9f8d329402ce91ccec507f770fdbbdbbef8102e9d02f67f,0x480988408820c8163567150e8ab35dc7e53fb3127893c4e9993d885de9164427d16093d8255e574dc29fac957f2f0588bb2d020b4b4aa2b993da4acbde49faa8,0x4f51b56d486e4f3202d08337febcc10aabb3014ab7018ada0f0f3c3c0b880eb5ad48a43aa9155069206baf5aee51566aa3f29fd95c7ae3e27c901eb1497e4128,0x9794869fc31dcab7bba6f1582408c420443064634b625f53288b4cae9fecad8aeb62ad8af4952b97066ca614e5320f4d94e05e9e7f13859820e45ea36bea5616,0x500d821e3d44b657a96e756379542720b52c59c91fdeafd5c66c2829e6d3fe1d4d5906c867969bb5361661d92dde96378bbd4c37a6de925f55ceae925c512f65,0xb9d417a4bbbef57e9aade817892fc6f570330c731e0319944d08d095d2e06c0a888118c4108a0e8b20d82408c22084306473312ca21ccc9491a5c06dd7d71a83,0xacec1e2b2cb8b869f63103bc6ef1bbdb6c7aef4b76b5db325ad27b574cced5ef1bff7f2bf40a361a6d504df8be66518ca6b5b43762b1506fe663df4d8acdbf6a,0xb6d9fff9203f302074160621298731ba1f8c3998865df9dfec01418441fe5f33a31d4b1577875a6d32cd68738e53b995ef1ad3a4f38c9d2320f160e4c8c83c42,0xc6b4f50e2602125a409e977bdbf25c130481984410820c8b37ddc87755f55dd62dd31376d434bd90298c3767783cfe6a478469afac929be2417621d7a8ef532c,0xab2fc82dd0b4b735166dd68509581633358b0c7f3be77f85c95371ef494db16b196335d8cb0c666b837618c45e322fec791167450190641935382be0b67b032c,0xf4d52f1260e8c681a03ce25d4de9790805de715db090602c6912e54d912b2a024f430a39b7241a7f0fbf1a6c1fef0bcdbfe6901ef7ec2419dcdb1c04ba013fbb,0xcdfbca2d32bb590d4dd8aff7fe03a1a34faa47ea4c1ad246958c0b0481182420860c80582408c1210430646b285f85de4a03c517f554052a8c092c9d3e011d5d,0x7d112f80819d03490ef10e1786e41d29170a6467ecca2ddae0f8afcfb6c8d907f1626ddb497033a26b85ed56c0a8d0e918eaa6a5c9ad35ef0ef0ecde2f681bc5,0xf9c115ec6651af96c88b09d3aba506ec2b209bfb104a1184410860a8b66c40658ced09551a568f06aea61ae113c109e12600449993845d12332975b6cbc6597a,0xc0a591ba95bb501a863034008a2f68492706b5a957356994972ed55f78e36e5631b90df257425110131081104191f005a252f12bfd2f4bda05408dd305da80cd,0x76578d0993ca459d6bc208c128880988408820c8f92ba128880988408820c8b7e5f0016094241081104191f02204a1208408820a8094241081104151595cecdb,0xf1d92051e8e655efaf7dd85adf97b7e53525ac9f55b6dbf5505a26794c169328b5a0b04a1208408820c805825090420441064497906c45844bc49e252f4bd2ee,0x2c92335e90a0c4511f8750eaaf08fc612c987b5e98cfc6028993c4baee5898e56cac5d451b56d6d164f8487eeefda581d43aa23c36960ce1fe9bc0570ce4bf2b,0xf576b8ae8b51d8861e45bf2df418b0aedc5df76fd5418269a4013a39d57ee2aea06754ccafd34c8862f8f7a47d24ef1ba66f5732abaa9b977297530c5967b2ce,0xc72aecf24391cdb92f61d88ea487721319c35e037c18cd780df063107fa83d4bdd74a2f186419058637e3e05145ecc5e01cace059a8d69f619cad330dd76efcd,0xf998c9f00aa89aa70ef0ad422de975f45b11e2cc20d91b2f6a6ddb2b6cd53c175a1f09c63f6b19c18cb584002d5c067205c407ff3ea5938e08a9bd18eaa6db0d,0xb74d64592dd2ec479ddf7d61e6a66ef85efa760cb5d8cb5dda2d654b8cda62302027c9f38b062c0fe07280c0cad1d7802bc530f78813df1645e0f15391be7f0a,0x8260942404c41041905314c5363e072cee59d8efc1e01637c78fae104a9b04b85e25e8ad8c763c75ea9703e2eb4b55c5dc175a434fe2db60e3a9f5bd28e04660,0xcee4fcdab463609e6ff7b04d597fa19941605043048105477d13f782c0a8282182410820e89c4a1623ce9dc9f8783193cc08a10c1cfc13a2a37454675f6314ce,0x913144f31e59df67712618e962c17285dc63639b9e5dfecf01098a845507a2fa35cdf9c454f3282c0a08609020a8efa27ef058150504304410644e2d9b0c5b47,0x2c0a08609022083226289e63cb3becee24c31d2c582e508c64f373cbbc19ffcf853701a4e0c493d6c0684ab41504c4204410543f13d9ac994160504304811041,0xad38279277e58e5b79afdcbf32cc0e8689fa12f7743d08e08962c1d32bb49601c118d8264062eacc29b80d2706249eb49e095682a0988408820a87e27b359328,0xdd192c0f4a4b05e7fb439f9be68458df1982e330d6229d5d17d65a4f6acdfef7596392ab80689c032f0ad8e09632be97812b1c18e7c64050c38c72449e5480d4,0xdf2ea6f895575395ad67f283f0984504410447d2b15975d2c02b631ff12ea7ba9c7793f5fca4636a00d693d299a2e8836c62406fbd6a601b5c24dbbf1f4ee8c9,0x64ef6219baba64c76fea029e2636db0d643beb3e2409bb95905ef315bf959070590ae624394bfcb92220d355a999b15eccd8af5a22c7ff9221093115c900fbe4,0x89d859aba4f64354e207a64323af566464752b66568821943f731c8e6df9c68d6cf5852929b2b5934a9b31534a9b315a693ef714328c3296b30ba82ce64dd5de,0x8000a833d0679c878046a4059bdae3838ac650a37a560ca0504304821041500a08609042082a0d20729ccd5552aac69a3c48a8341a0c6aeb5a672c6f47d03240,0xd1c76bc2b13b6f4b004c12848210220832297a5d82c4067acfc1502f7348abfb7bbeb4acf3941d43e0fe0f412ec6ad02b20bebbb55ee693040a461cfbba8016a,0x274bc0f4c8d15079748f4aadd158865d0a11be4fc4a5a0a992c86af226822ca80f9c22b639e029581c8056bbc1dfb3e851a2307bcc6ee2e1437c2fa34f976ba8,0xa59f5eb294da01f878c6a400fd81d37c942a025adb6483c51123bd78b533db77a7ebc130481186410820c819048d9309de06d9832af34e51a488a02c50dad593,0xf6dfc784e108dc6d413d743b3402e1eba1d82384c0a88809822083a1dba2702d0c352cfc907be8635211ad19f9a5ff0363ba5fe74fe97a7ebc5a91e9faf0acae,0xe8c329ebce7ec776e11c2609013044106402d8a322f27e11e4e75dd0b8162f1bc3cf5db83ae03d7f7a5dbb61e05b147af724d50aa286e0b04a0a04610820e86d,0x3cb03f64b0c08c96d86dda4f98d2b4bbaefb290da827aea5c20d3b3d79ab0cee05dbb43f2a0513c634c8b7a641a64b70ec6e708dc3aef0f702dc18653d79cffa,0x87cad007bd06b5251a9f865a2ac1ecc9654e1444b5f07ef5ebf95d810c45275af5f95c358264f6ca9c28896b95e64fb6ddd7b2bc776c084ba93c37c737865b08,0xed64f58bb2ebaecbbf2ef2a5aae077a15c6557189a7d5c6139a7de96d40417ef185993edfcb5b56467e0a0860902088e95fe7fd3a5cab0fa74b97d9065407216,0x28ce7ea05c3c717f4028cc1ef2c846b467e697fb564774a5d96bd296bd271a9c896bd271595c46094230481104191d27b294f6435371ef2c84945f50f9766520,0x4111d75b9d7461978c12c0a4908a30cbec4e703d22384c1202408820c805a1c646cefeeff7f76c72173734ad28c4010199f8c248451a275b99fa52a1390ec3d7,0xe8af98d2b4bbaefb290c401eba95edcecf5e68270584404c1204410743816076ed0f09c4404c1204410640283f31a641ab3f9906990b5c3b147aee5437088210,0x3079beb36c1f60dee92d8478260d45410c210c190698479fcd3d2857b0270bee121302821842182a1f1c606a50d913c343019a5e9d61430a8829e8afd8db2444,0x2bfdd2059a11416871916e00abb5405502fdbbde9fbb6a7629d8659c6124228d42a2b996718c948add1ba08e1302a1204608820e83d7ccfcfd40b878fd2380a3,0xca761eba96d51a4ec3d79a110130481104151fcdd1dbb43c261101304811041900a0fcc6fb190cfd8df795cb5378af959560dca6e01630ca58f3db4b38c32fb4,0x12044106462dbb8aed814b71a48721943272790f4bc338609db05990ee8c7543bda69cb3338992398cc62411e4381b3c1501db554ae3dd9f8ae45a767fd9fa90,0xa209ce8905ab4d23b52b4ed2b10492233948dadd96f706e2053dc47b5c14bc78eeefb7bf3ad7456965363ac4a8eb12bfc4e8c4ff4f1e4fb03799654e09845090,0xa52a10fc3c6d0797fe8f023489e0ed04e18acb5fa21e7f3d1e123cf1c91ff3c160d154e39a25811ace5700809fa0f7f55ea79ac71a779cb53c69814fb571ea1b,0xed93e399ea9a5696d9a11cfe0e2d961768e7e0d384e587857f87bf3f05c3876df4028cf1b41e78331a03e629eeec166ee4c1b93699a9f3ee4da4575b8bceda6c,0xe318fb8c130880984408820c83ee31f7dcbceca575dca86e1104208223aeb73aedb14238799616c50f56171ddd22384c1284609022083a016841fce77bf6c3e7,0x10912900fd3272a4568af98d2b4bbaefb636c382be27cb6ff15db41382c228282182408821088ee606e995c271141410c1204410740283]], by decide +kernel⟩
private theorem c92 : okE ⟨9,2,false,0⟩ q37 := ⟨5, [[0x762a581654794ae481c86cd2db52752572b40e1419abbc0afcaefb9d5eaba15bd57572f9ecadecada0721b0cf043f6b5641b5f986869920412e3c67381819503,0xa5cb13a636caef515372fcf6cf84bcf6cdb316054e4cd5de057e577dceaf55d0adeabab97cf656f656d0390d818c21fb5ab20dafcc3434c9020971e0c3c0e2a5,0x73373db76408fa6c1622b6615c8c2f65515cfe5ef64bde49b41d33ed0a7f867e54757cb2acb5766ff543d25af9949471bfd576d6aff61af02d7a3f9021d73608,0x69029d91256aaf12e3a333ebc9d0d60a222f8f4b6c0c0186f286e40b8992d1b1635662f8e8a22ee63d2db74fe9fd3fa7dbd253081177a459109f4627c8b33b33,0xed05494aa0fc90da077aa1cafaa1f525ea8543dc3dc3f5eb6b29cb6b2ceabc71afc66a9dff031bf921b40e5c28459721e6b8b91a15cf773ce2e4ceabc71afcc,0x3aaf1c6bff1a40a5256aaf12eb23d4abcfa5449fd244bf95132e7da44bf9d788128480988408820c8ecb87b87f6dd93f5adaceaf16c2e5c82ef4a0539da00699,0x6102942713c7ce88747c971da0a929541f921b40ef54395f543ad42a1ee1faf5b594e5b596755e38d7fb354f818dfc90da072e1422cb928572cad73ddcf38b93,0xc4709815090210c190c5f1280a149ba66efde66fc2db59582b6b2b6b2190cb6e84c2284609020a88eea19e9394b093f9d12d726e451106f1e96d831fa4d903cd,0x186fffaa90e5a8711f81e921b200b02c1284810860a8ea0d3b09825090210c151a3fc575d9bb6715]], by decide +kernel⟩
private theorem l93_38 : q35.length = 1 := rfl
private theorem c93 : okE ⟨9,2,true,0⟩ [initEqs ⟨9,2,true,0⟩] := ⟨13, [[0x8445c0b5d1fbc807c9d5bd1fcb90090f8d5f07043c66eaf25e49cb25ff739635bed13fcd54b5293d01aa55293d6c544200efb00a8f1dfda05484c14281814283,0xe070451473fc0728142e304246282a0a8247ef206f302604c05bd1f980d84ebc5a6f503e227ec8c5054123f79037981302602de8fcc06c275e2d37a81c473f5,0xed38735b31ed20e4311eefbb60296468fd054150557302da085dff0b220285d37bbc9f79ac79c084bbdff2e62a0e06744f97e708ffa8fa29fab705d95fc2b50c,0x390c47bbeed80a1d1a3f415054155cc0b682177fc2c8809f94f80212bd68fc97f2fd5ba47e70ff302604c0efab9800e051e0fd47ef2505ccd4b6900154bb4f69,0xc84c6520b5e8e43878f13918a091fbc9eb5cd4bef19ad4bc61fa8a37b2973607b6029586fe8aae60685cff85805298fdbc9415a400552ed3da7b4e1cd6cc7b48,0x154bcc4a5cc46fc3ee516378b05274c3fb6c8144e3f7a135163516ed2466bb4e1f98b98976d47bd4a6a2edff022d031dab33d67ec11149a3fdf1ac9bd669103b,0x8aefb044266ed48a72774f3ed9800e8fbfcc0f3fec25931cfde45c382a275c46b32faa16205288d1721495ed1fbc96ce0756f47c77eeae681511013044105473,0x51b30294075f231231236eaca5fbe1ca02dd08b6349f930b7dd27ebc815563d68fd13d0556974e2d9800fde2f303cf02a7c6891fbc8974e16f47fbc5e600386e,0x37f01bbafd058815913f58445c2f206eebf44e1bb61108c1f8814a2375792f2504e980f4136103f87f9aa96a505e0bc17a954a0bf1a777900e7980a8c1c5a581,0xed24c00aa5418a970e05896e62eefb3056ee2c0a301c6b226b77c3548216520b400c0a8c98212317911513e580437f01bbafd0405284e04821eb7911513e5804,0x1752e5a954aa3153bcaa5271304c8050b8cd209fef97f8b9f4f250942408c22044306403fc81e5206990f83a81547ed47ed1f56ebfbcafe15b68187d822723fb,0xa3ff725e5d97608e58f8177757eebdfd2a7f8dbe4a20ee8cd11f8003ba0391891879b8021882974c0b51f9818dd5da8feb7fbf7f35fb9581fb837b12baa2469e,0x796ae77b3c0eee0c10a0bec987bfd52ff54b6e1e2ea5a3bbd94a6ade6a2e6814481a3fede49cc748fb1c5cfe1911d5a0a238e725b41504168247eac1e82bc815,0x2a59a80d9914aa5ab2d51b1c431af014240ac99e5f65ffc2a55dbf20709284697224c1e42bc80ea96fc092860ebf8d3ed9f606744c5c0ce498ba3ff7ea3fadfc,0x881104151a06c052a96afb4e2c046d960ec2ec2b640a179fdbfe5e72ed3ba06f98c5d2ffa16a6704151fbc815b82fb7f353db037cc7356eafdc352259b1fd46,0x9cb39672d5dd5f672d7bf8ebba051aa7ece5f6eaeb5c5d59ca8fb5b47e89c2bf83c4f92a0317630285c76246231e7bdb9baddf267f5323f792fe89ea5ef0d424,0xaf951f0aff16ffa85f2039d07027c23f7900f93ab7a3e3b5f757ecb5cf6c1c11099da8fde49ca50a97195c454bb4f69ed387e62b7b48ba95aeace116054a8d1f,0xfcf15e67da4ff26294ae26ca8982c93219028a46e981b83d0442050e8e04821adec6abfb29deecb3975a3f7902b9cb3941d3be2b80e021b4af03f757d47eeaf4,0xa8ff74ab888fdafbf9a6635d5c47405300ed0285472308ff4a89eda0aaea5b775989552a9477112c54a24e4c0970286664170c5520b06a1204410860c8a971a4,0x3e4efb757ec76beea976056f0fe4151fb7ba0ed5c447c9d7fbab756ea8ed5dd5fb028f0739682dd6d752e35290c54b87b6a97a8da529aea059ab69a0298468fd,0x72ce57aafeb8ecab812f041de89faa9793c5138d1a5708970e0a72e205644f805142d6a492a944b30fcc9bf1b9bed518fe37f05189e40aea18547dfef24e5ab0,0x160544408c110c190a387b6e65872aeefd7baadf9efe8144e3a0b75bb4db52e35290c61edb9928733f9286bc3db5f814c0307880e05188f8227b688f83ce547e,0x1947c2bfbd86aeac245e083b2a37757847ef23be0c2de8fdaf9a7ed11ede7a810f1986e8147a3af9ae043d9cbad1fb51fee88fd5c447e76a8fe0f1ee9ab6a5b4,0x18213951f9f47f936b77eeaeab77f9ed6ee263da4f9a9715266a970fff8db03ecc85fd7e05198d3ba07be0d3ba8fa77676eff3dbf9fcc97d6167a80ce49f017e,0x7d06cf15e65fa418e961261b540a1b1ba606e0f410151830438021230f732d5c2ef7570d44c36f2513ce5077f0541410c11041500a8282182408820c8f3c0d87,0x2b7aafe0a08609022082a01c448390837753d9b205150d10203b793a544f6d05566faa54aa51d260880bb0a5aa8164c097028627103be0b06a1204410860c8a9,0x73ad4adf0ffec188c2d49815e1f3b7814ac37ff1575856eae7f6efd0294c7c01c2a3f6a3fdd2ae223e4f1fd10baae6a814c0317176bb5f98d7396f951f9cb394,0xa9ed1f0a14a954bdfbade14f17523e54fdd64040a1e9d13cfce54405327fecb39542050ecc1047fc513dbabab0b576aed5cfaf3940a149ce547ef25a25952fad,0xe9ab6a5b4160544408c110c190a387b6e65872aeefd7baadf9efe814e63a0aded243fa9498130218c3db54a1d4a44c8979bf02aa060f101c0a7b1eb043848c3b,0x135dae72eb47ed47fba55c447e76a8fe0f1e]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c94 : okE ⟨9,3,false,0⟩ (q38.take 2) := ⟨19, [[0x8c1212ca46e2db6e2ce2354f8f1e5abbf8a7771c71c57d3bd0adb5b74e98946191e57db887f23d2812071ec05d1c54e03b527cd8b377458e56c15263c90cc7e3,0xf20a8282188408820c86865a95e72d8e43d8eb771c71c3729d6ea6e53b7e91187374afeebec2f6174a0481c6af25a8e1b79b6c0ab41b41b629d6143e87e9d312,0xf25a56a6736a625b53840e351e2f72f7248f7153bfeda1278668f40f369069d3b93b96642526a29d559f0212935142526a2f1c118959d4cb3a7a36819dd36c2d,0x6d497854c54312f0a95740ac21c6b74e77470adf4c5238d6f11c94c7111036586014b90b4b26fa5f4d56a7555460cc905c160542410c12084108462cc9febf98,0x72776ab5fb4ae8c757eafd5f46209cb7e6333c71688c0d38124880b0b70338a5c418f0ab0c7283ff0dd0dc785b8d673a1472d5c7a8af388ffc0817611101bdb5,0xe42ec11c2609012084106408e3304a0982410820e832c3b9a76758d51aa880b0b72a3a1d2543e550b2b7e072ba42431ec68b8fbd25438190338a1656fc426c6b,0x820e8f02238cc1286609082083a0471182504c12084107404e2304a0982410820e809c460941304821041d02388c0982420820c811c460941304821041d1e04e,0x8cf3635c15c1888385cd31cfb08bcb19e6db3976b95ed647fedb5657bcf3e575a16af222bc4283077d17def92af384e230280984208322af384e2304a0a02610,0x812424a484d399f531e395f2b81dc257310b7140c7b64ad92b3169942a1382a2204619042183a0f6e38f53b9638ca329dc9dcd77ed3c32c742499bf8b0518c7e,0x811c260943304841041d02384c1286609082083a29e0d17620aa2384c1202609042083a0611c260941304841041d0ac31c4792443105d14692e6525951ca1659,0x3b9c17177cbb3012e367aa749b7c769c0a63503d8ca2fce30afb3a731a123f9c8d0f4d2f66af704973a20d8dd3774aecdc67625d882aa0aa2384c0982410820c,0x18cd60ca927277a957f24786891e24788e31024d68ac01388c1282611020c80285c65585f7ec6fa05f943dd0be2ffbc3fef7111284f47edf88c19107efce2095,0x70982404c21041913bbc7814a632adee76cd2ac559cf575d3f849412f3a699e8a87ad6718bf425f89e5db3ef382a82f09849b52b3354affc006e33b56cab1565,0xe300a5d45b66940ab318eb59d9db5075875ad74c415ee032ce6fdf8b92fc0b51e381d0fdade50bea31439562ad957e7aa32b1793bd4a857156cfe8524b45aa44,0xbc5abbd623f5fb4d04d04ef4e6164228a0b0280982420820c81d61d6134228a401c88915359b8423f11c240482104150772229351767d66ac204de77934adbe4,0xc1208410940501388c12026090420842060a0271982404c12084108401488343e100274d075deba6813b872d0272d31d74812206570c460942408c1204410746,0x69c0c02e1b04611020c837be3d4101a290e0a8280984450920e811f9bdaf3f52a9082d15af3cc67ea542809c660542404c1208410945ed91282811c660542404,0xce77ad840bd36968757cefdd908309e59c6131fc6042ebcfc658ae75e705c360542404c41041d1632a340b82c0a84809882083a3d43f6e8fc11f6f22c0ae99e7,0x63ad3988016050130484104190778d04d0480160941404c1210410741de9cd39b19ca7dc4440d8a1bf7f797e05a8efe0ed36356a7d7055eb8f7555f342189bbe,0xc3118250902304811041d1af16aeea48fd7edced9d670eb0eb0b211450e4448a9acdc211f88e1202410820a83b9fc888d58409bcef2695b7c9c634ad9a502ad8,0x517b644a0a047198150901304821042501404e23048098241082108182809c6609013048210421005400d0f840075211a0ebbd74d02770e5a04e59f6204881c2,0x11f6f22c0add9e769c0c02e1b04611020c8504048af8f504068a4382a0a02611142483a047e6f6bcfd4aa420b456bce10b8517a950a027198150901304821042,0x4d72a68431377d9cef5b0a8da6d2d0eaf9dfbb210613cb38c263f8c085d79f8cb15cebce0b86c0a84809882083a2c6471a05c160542404c41041d0dc43f6e8fc,0xb00e42d21456f7435b96fcb06aa21e2708e4f8e27736adad84b6f9a1ba1a9601c85e471bffd5b791c6e10120a18dbf8b18ee81ad9320d3278d5a9f5c157ae3dd,0x45032be6c29b2f7358b3c645de938472b6c1ceaedab6adc4b3757a96bfff42ca4e37fb068f2f1e5e370809050fa45d034f08b8d5ced2b41b41b2aa5bd56dadb4,0x977db3c76cf5dad60d367c40e4a1fae35dbd22bae5731b9053736b8c10373b9cfcb9cc3a21333e641d8f99f2c83b20ec6d470e18948a9454f4be2b82aff81a78,0x7d85e6b9efe0aadb82378375e4b24b06e10120a1bb0e99f5cfddc56d7329c43a6784ce9e6beb4e196b0704a77c5ebdae3e409c0811f1f213cbe8de8df44ef91d,0x1505023088210c211d2f252103bdd95210215485509c160942404c120843084011006380383b7101d8259c12df2df201dc68afd2b9c2674819dc1582b0e6ef4f,0xe7b82db5cfd4cfd8041322f2e57eae9cef48260e26f517be0d77817a40250903308810544967b4bc1d3259c1dd619059a374132d490bfb4f9f05529dc4417098,0x4e78e57caf031098bf0e2818f76f8b61b4ca1509c260542408c3208430841ededdea772c7194653b93b9aefd124928a658e849337f160a0d8fd199bc77bba89e,0x8bb0470942404c12084107408e220260904208320611c250901304841041d148f74a2384809842082a00efa5062b078dd1938dfdbf02f6420b9ce72484825542,0x4ac195fa8d8dd3751720044dc2494514470942404c12084107401a594511c2404c12084106408e0b04a220660908208420470582511033048410421024925146,0xd9b35cd70160d4240482104190329ec6a67fb704a414557811ee3b24d24d0650462cc94f2d401dbef78f9c6212b8d99d7225331b484e634247f7e1a1e9658cf0,0xc360542404c22084108402e0b06a1202611042084214817058350903308821042118dcb580b82c1a84809844108210854c1024ced05bb4365d98d9b59b323c32,0xed6e17b7781d61ddaaed71d926926857133dbc2609442044105452f4bf676fdbdcec8bf79624d91ff1dd73134323baa6ed50aa0b82c1a84809842083a3d12c05,0xadc89d8dd50acced376aff7d41b82c1202611042083a0b58a40b82c0a848198441082108d85a768b58a980e011a034bda0a2b1865c60b3d25d5779ac7b3a3b9e,0xba1f77104c128481184418860e889b78b3233ab68128481184410860c8283e3edf8c259f6c1e9d8fadedeee90111825088110415080a03cb126ff778edb98adc,0x8282182410820e80d8150504304821041d12f0a0440b2b1db4bacd97e5bf992fb4ca42384c0a04609042083a32ea95ca0add3fe2c934260941408c220c190dd1,0xdd19aea74da5d81ff5e63dd7f2a434e36e0e32592581b82c12044082a2cbe4b1b8d2a42b2ff6d98ee1545d8bb65abb0aa49a49a15c4cfa19792f0a06bd082c0a,0xb82e1206611042083201711053088210c191ef5a40b88c220a611042183a11a7527e029126fdd7eeb07bdeac08dcfea1ae8d5fcf7c59fa3c7d7bdf4ec3483ba1,0xf6e01ce88b8a9a0d18592d9da80a03b952ec0fdda5d8297f772dbd818b14bd435d0741308809842082a18fea3b05cf85fee5e367ab0be933b55e96153fde5604,0x16175f5c6ed1a0ddae304b04b22a82cfc6387abb3b5220185624eef1c5dc0700cc260944404c220419031764f8501af03a9c3c14e0a7c69f67b6e44785715c57,0x1053088210c1d0b9c16f71bf75fbac1ef7ab02373fa86f49abf9dbdb3f478faf7be9d86907743ba0bfd4ebc6070d6698ecbaace98c013addcb6fa5e97405b4a8,0x42082a19909d2e7c2ff728ee585e2dd57f2e9f0e3bc2708c2208430545a0b86a2202611042183a3bc80f0301520b45d003b5ef02e130481984410820e805c461,0x64028593e17daf26124e1e0a7053e34fb3db7223c2b8ae2bfb700e7445c54d068c0536ced40501dca9760dcac54bb052feee5b7b0316297a86ba1d213088098,0xf40ec71fc80e1f1c09d6698e30355b797f6009d6ee5b7d2f4ba02da49a7b0b0bafae3768d0c8eea946f945757676a4b0f30ac49d8d668401b309825110130881,0x6001e2aa6ecc13699a9b93f4242ce3727eefa13a3ad31728e09c251504308430644704e128681184208320f3a9a7585ac2d616b0b3f50ae49adaaa13c30148f3,0x9d4205cb03041302b4a7b84be3bc1da0f19a8b4ed982749dc86474297dcba7def79d0e919064351123866affb977f74a5c69e9830d95ba554ed46a1d2a0ec70d,0xd4f1435c84a68425c4ba82c1a8480984410820e8997149387b94ea5dfa586f394f4ae27037167dea532e5d997659b0b42584a328b56b1ae6b845e4ea11cc32bc,0xde3d30910ed2a6bf170c1304a1206611042083a389c0ce098bbf66b743d0bf28e08b1f133f280b0f688b6adada209251758713819793b4aecb34ab05ec9bfd1c,0xa755459f0171141408c220c19044fbf080b8481184418860c889b7815a337f696b6471f1ff5eb7a584b3c0831e7f37007c5cf93653bf32baa5b91684b096fc5a,0x6650581510c2204430641f1ffc34baaaaec1ccd291338ce6e597ae7e0584cfbdff29d6bc065e4c5f7e0584404c2208430644db7c7b3092fb4ca422ae5c72dba,0x4348bf03e87d6cc1fa60dd3d9beeab7b30931a3e6c17f6d4245fbdf880305de400376ee46f037eba06f23714e8233634474d343da7876201defc4024bbd8e177,0xab58d735c22f27508e6195e4ea102e58181498161d3dc25f1de0ed0d8c72f09f86afe077673107ba9ebdd5b91f754d738977ba1f7217f5435a1c6abe3cfe1a56,0xbf9da57659a5582f64dfe8e6a78a1ae42534212e25d4160d42404c2208410744cb8a49c3dca752efd2c379ca7a571381c033ef529972eccbb2cd85a12c251945,0x9df995d52dc8b42584b7e2d6f1e98488769535f8b86098250903308821041d1c4e066a4c5dfb35ba1e85f9470458f899f940587b445b56d6d104928bac389c0c,0x3d98497da65211572e396dd53aaa2cf80b88a0a04611060c8227df8405c2408c220c4306444dbc0b0d9bfb4b5b238f8ffaf5bd2c259e0518f3f9b803e2e7c9b2,0x3c3b100ef7e20125dec70bb833282c0a8861102218320f8ffe1a5d555760e6694899c67372cbd73f02b367deff94eb5e032fe62fbf02c2202611042183226dbe,0x60941208410642975d82c824e081ddaf6bce083408c1208410543ff1a043495e730d4003b401e1a116b6bf666be56d762bba9dd72e2890c602526e3afa69a1ed,0x1df0384582c0a86811042083228700d0ec2c1eea1c98dec5f6f96a53811341c58d70ef7bbe0c90c9efaa572a604709825050210419019395dda89512baec11c2,0x1a18eb4c664f8782e0a8282184218323c3e38f38d51a7ea7d389b5542786028ee7e81d8f379601c3f38753b58776bdaf3fb89d075311d66a720943d330f1a0e4,0x117bfd678bacea0472b3eb098251101304821041d0e864193d098251101304821041d083c38ec182a1984410820a8e1c30a5888bc42b251721584d67acec7181,0x1921d16c598ab39bc46094240482104191688c128880982410820e87412bf4fbdef3a1d22304a2202609042083a0460944404c12084107420f1399863bdd]], by decide +kernel⟩
private theorem c95 : okE ⟨9,3,false,0⟩ (q39.take 2) := ⟨16, [[0x7ff38c1a18b848cdfe30432b5e0a8281182410860c87548fe63ef26215cc81b8e04a0a0461104218320032d51680e3d6fadb34e3cd40fd1f309ae10e71c15263,0xf3279e8fe0afb95e648eb6eae0a65c69f621384819042082a19b9c0b8141540d24229dc88e12026090420832131e98f0b4928a77312a273c0044a27aeaef2224,0x72aa6df33a6ab538a61a7a7ed1f299896aff29044a0683b96ad7a7886b81d9ea5703b388a4845c38924845895131c0e1df611889987dc70457e7e7d67e3538d4,0x5a3f884c0a82821824083204608c12041105afa91050e4a99eccdbec841f29fca7cadfdf9e96b884c0a82821824083204608c12041105acc8474f8d83251e3fc,0x8a11022082224af6b23d46437ad66f34de434d591d91dba16f488c1182410820a8c44608c12041105af6417fa193bc246373010b71feccdbec841f800e5bff3d,0xa6ad72d7352cdeef24269466e096371a589c349b8cde3362753c89d602faaa971b89609654b37bbd91f8419b8d7391f84702084f8fa5f29edec81e2139282168,0x1298e4889d17a45381033be65aa3e5a96b6aca782b4cc19b13973f89c67056e54add4dca94d1f779993c2009e69f9a7e11c08213e3c0481702c5ee06bc8d0254,0x915661930ca3e4422b6cdb285e47ee63d10751be2e38d36c2719919a784a54e42458c04042a52440e8a4881d17d0dc1408c2208410644c75d6946dbed6c4e89d,0xe2d4b5bb9b878deb6f5249de3b0692522f81a97df03e062744e8aba7a904e2304a09020a80286866798648ec350d0430482104191577908ec350504304821041,0xe4857b6dc43edcb411aa7c60e70aa16faa89d13ac54b8dd0fa1fa966f77b23ee46e2dbc8e75c09038fa58eecc90903b52608497dc92bdb8982ff8735c3a55f91,0x3db606774fd47c72e5e70aed585a9c36ae7f699d13a27372a56ea6e54a68fbbccc9dc8c1bcd3f34e75c09038cb5b5672c8271a04702e06bea5355b6b6ea59bdd,0xcb13a275faafd5ebc4fb5548980db0f5fa8fd5f301ae23f7a791d91dbae929b1e9a5ca2191a67d0413ea9531e98ff6559cff8cfe7c939fce7f1382c4a63be2bd,0xc3ec2a7d36e89d139462a5ca54ab28c54b94a8d77b98a6868ab72ee59ac412071a3e477d2fe95c11289a3fe7adf32e5e7cbcff7e96a5a96b95ecbaffbd89d3c8,0x5f529aadb5b752cdeef647bdb6e21f6e5a0837be3e963ba5ad3818ac982125f724a11dc4c152c39ae799820584c0a8461904208320b1e5a96a83fec8ec7d45a9,0xc0b816e54add4dca94d1f77b9baf6f75f617b0bb4106f7c732703c70aa16faa89d13ac54b8dd0fa1fa966f779216e46e2dbc8e75c30638fef964138d02381703,0xc8ed64b5a7625ac24a20d1a67d0413ea9531e98ff6553a54f626f0274a9d2ae048c4a63be2bd3ad40b634ed47f7c82a0a08608820a8a27e07a64e5b15cff1339,0x57d6ee40f91d99f968ff49a4b09ef1e9ee9f20369a68f855be656b7357a6ab657db67ef1b50a32b6adadfaafd4d2e4ee252ab1b61ebf51fabe6036b47f7d3c8e,0x863d3a954bdf1dd8975a9770b1dc1b480ef18f15304051b8dc10213e3113d475ec102ea5d66f6e6578790a25456af5af4f22dac55d27904b252282d8d31d41f7,0x603e4060721cc72b06d098251101308811041d0a94bf7cf9f74f9643ef6d13bc07f8a54160543408c21041908f918a54470984505043148210c210c2aa85855e,0x188cf40ec71ccb57cc9bbc2e0b06a12042082a1494fb7f5bf5a4b219bb17183af405340e65abf9bf7c4470982504410547cd69fab22b91590cdd890ff0adbcb3,0x8a1b8a3df9fd1b02a1460b06a0a04611042183a2d9c6584c12026110421832011ec0130480984410860c89903f327e622cf9a4b8717a96d194df216b1c652d67,0xb29334f23e1c6e8f80212a4d90798144f302ae707de643e583152f8481c443bf5cafe130281184408860c87f7bbd652f5197d99465d9dda0e07d68afcc904c8c,0xe7ae1cf62601387f5094908a06640dfa7ebd4dda48fcc04c1202621042183205d38980982404c42084306425c0f56051c4c837be134b8b982605c3dfc66004a7,0xe058bdc0d78ae2bc754bb84d72d7352cdeef64769466e3769b8d2ff034ee3e97577b32063a262e086f28bc8c3c0b4304071a1b70fdedaaa37fb77a845987a959,0x82a1a51b7d41b84a0984410820c80dc2504c22084106434bfc0d3b8d837919bfd63f88900a285f5552e769bb4ddaa966f7792151db8d7391f17022faf8f2a49a,0x950efd2440e8bd9f886d52bd9ff67e2bb817031298e753f4aa3c16c79cc88fb45781e00d13ef2c049ae0573f702670ae2bb72a56ea6e54a68fbbc1b826110420,0xd20b06a1a08609042083a25e7da3e6782c1a8282182410820e8978b3d15c4cfabfb7a54a1069fb98f45483bcedf1c696084f4b32334f09e8a86b963bdefc10a,0x13088107402e1b06a2202611020e8a962a1aef02e0b06a12044083228fb820b8ac2a88821022083a0170d81509022041918f310bebe36d67a6196d6663e5e36b,0x128f25ada38947ba805610ed4db017b9fef230005fc4085e3848dc06cb0ccf5a1fafac3a1388c2282809042083a3f9463f8e905229aa355ed4a8ac170d835110,0x7ee2df0369a768470405c7d32343dbc89b7f614d626cbdda077cc8c001b48ec990fbe2c13f716f829e33e0a909f3f7c93032f34911fbe4d56f915002c2b8af47,0x48483fa439ff42bf04082a5d62cdc1949a8a7adebb8432935146526a29dc85d81760af4ef4d821705b1a7df329cd8c46825ceaad9fb91f6000daaf08ecc581fe,0xbf7e5bde5f78648c24445d9df96fe0e0baeb08380d8150902304150cdd528ae2ba4c8ee35b0d6cd6017647713f960332e6f026023ec0017f23b11ff5623b1fe6,0xdec01304a1204408860c809eae623290e7cd2058150d023084106453d44e7c97b8bdd38009f73ee7cc24276802304a2202611022083a3df3b3cec84851bf3d74,0x2bef7bc3bd2f012d9ad3fdcf9588bc31d36d1950c7115f9c1a678c10e008736ff9b97c072bdf9b7fc2e9e8d68a551f0ad1f2b6fe0e1304a1204408860c82f56,0xaa894058eda69f51e3d7de06403e8194b0165efa9bd7d9b73e74205e180184631dd58cbe6133b38ce80a9f754cad92f9d2c8bfa969fdb7a2deac3b7c1cece33a,0xd980be2ff329663869fdf2ee750bc477989a964fee3709b52cdc3bae2c716f67ee5f97a0c542fabafdeeacefaddbb0e9b19c58e2dce83bd285c559d9dbf7bab3,0xa102f4d36c63bac65373fa94b8856ff39506eca60cda077c4dc87bb9d9f48cd874dfce310adca03ccfdf8e7dceb06e43ddce9f71051c76d3420671e4aadf828b,0x9dc7f3a02ada6d017f9765f8de2fd9641f1d5b78876fa3f3b8fe7405497d567fa7727eef514b41fdca6d3b8e9b69411e39c7bd31d3df30ea214429a2b3a1b9f3,0xecb7ba80ad8e1633afc406a7e3764bafdde95b9f77a2f2269b14e7f904d34a18f250f04de330ef17f99b378677c4d4c7727ece840d13af341006e3f95fb81cb,0x41fdca72290e9b6941253a6b9fc025090330881104191c3a47bae93d355a35acdca83e57360e9b5fe24d43bb0248384d41eec266a4d49a8e784ab349e83e5682,0xef17f99b378677c4d4c7727ece840d93af341006e3f95fb81cb9dc7f3a02ada6d017f9765f8de2fd9641f1d5def476fa3f3b8fe7405497d567fa7727eef514b,0xa00a801e63edc720640c82c0a8681184410820e8b4e99de4ff2e7673034283ce8033a02b4bc63dcef0479a7a388b3c1fbaab6f10c3bbe251e3318f250f04de33,0x643e40a4c28bde2388c0a02610820c834998c47b11e34911c261141404821041d112a2508e2308a0a02410820e811c26094120841064622388c2282809042083,0x98251103308410647bab3b83931e61867e63bd7f04d87eb1d5c7bb4eeafd5fabd9c6836a2f77117a007ebed29a0b82c1a84811020c8f939bc0983504c2208410,0x83207bb9d9f4b44474d4ce336edca03ccfdfdf9ee76c41304a1206611020c81eee75b4896443b69a10354dd3b6bb71cced435d074036cce84c2202610820a80,0x24410eda681c2d312c7fde61e9e0c2ea6df64a6908b74373e74206118e842f5820ebd7957f5c66ddbfc0b40260944404c220441074104a7f0ec84c1284819844,0x81c4a379a56324cb32fad2b69f6fd6fadb69098451101308811041d0e745e86790a5e6ecfe5cecfb923a3a6f0fda7dbe51a67fa76fdbfdcebfaa6ecfe5cedf72,0x7ad76647bf827bba0b4b94d62dbef703bce]], by decide +kernel⟩
private theorem c96 : okE ⟨9,3,false,0⟩ (q40.take 3) := ⟨24, [[0xc6f8df3b5cd464c428ec145099bc170d815088210419191e9dc723d3b95a1b2c4438e10b3d259920387d2413f61c5e0e061047eb1930022963bfd6388a8532e3,0x59e1bb32bc00db87ae53ac4ec4f4eadbe6cfc416dda14faab45d064e48a670e43179cd212cd729d647b0f4e82e1b02a1204610820e8ca86c1204608220dfee37,0x3f6bbb5dd4594697f714520671848e10bd2b09378665634aec62deb7909bede53ac4ec4f4ea40335e209001955770d7e9387c07b827ef305835050430881064,0x410c22041d01b86c1a84821844083a30fb77747fa83a821b82c1a84811844083a1a5d1fb774370d835090230882104210b7634adc1a5d8743819664944379467,0xdc22d013978dce1c5b819819b7f942ac31c67286c06c0f0b71bda0eaba79fcd1ca819aeefbf3634ee2c4f679c60e45c3e0b82c0a8482184408821080dc360d42,0xc188a6a8d50dce1c5b951d3dfbd3d95884c716fe83f284ff2b1a2e3abfde9ed776bb8df1098e2de133e67658176bf6956f73a0ba0ba0b7ba09cb287d664aceb,0x5012084107404e2304a0a02410820e809c460941404821041d02388c0a02420820c811c460941404821041d1e04d5265768471982505012084107474f356273,0xd5d5bcaeb8844290850a0c1a6e730d242711814084105408e2302809842083202711814084105408e2304a0a02610820e8f02238cc1286809082083a04711825,0x50502104191d2e92238cc2282809824108610805b6e6b7adecc05e0e664aa9874ccad3b8a669b7b9e4ee95d0702d2537b52cadd1018c1db53076570704c1e2ca,0x5d3075d283fdc1c1891cf26d583272454b950510981408c22084306462c4e0b0481184410860c869458b3e00982408c12084306404e2304a0a04208320271182,0x9b589fd8812d89ad926157efdb28fd47e14f2cd2027e13f41bddb2d98495f696696733b3a4c778878c2ca19364e2a6d80a319a5acf3efa5aaf09d9bd2ad7332b,0xf90e1fc3f84e40ce177b90d881c56df0886cdc1a5d8748fca7e759528ce0636062cccc044d8f7dec117d5600da85c42abff23a844c579f0f5f5c9f34323baa1b,0x3939ad8b35c7c00eee370f7573f81b3e4b952bfca4b9774838297bf088110220822150ad101cf9afd9efa3eac5dfdb4b69c6d04b9b4fcd6c556ee08a3c28f03b,0x910948502229060445188c86962ffb36dd65b0ba29b83a02e7436ecf7bb2e83f14dfca51734c64997bceb83a0fc2fd58b9fbbc9aadec82c0a8282102208320d9,0x9ee33bd59eac0ad3678adfe81db325af97e702bbc6a0008c17d6a6b769f3ab560a3f6d547f6864864c97829da1c2720670bbdc428111481c4170581510c11041,0x32fb1be32943b598d76daf8d64b4ffb6f9b592050c8e9c15b58dec2fffbd5f55b724f927dc6e00ba6e2b30f6c2fbdcdbe152156e1bc48435cd6305d6254dbb9a,0x9602c5d09c461143408c321045084102672c9e811330d263adaf61cb66daf605c360941410c4208450841bc75a91bb92ffcb55c170d8150902304841042111be,0xcf15bfd03b664b0b7bf38298e35000460beb535bb8b9a27b1725c5de9c61d2eefb74886adfcc2861992d5678493e7948220f3b56f9db3104cd132ff3e842fa9f,0xdb6be3592d3fedbe6d64827e23a70540637b0bffef57d56dc93e49f71b802e9b8acc3db0bef736f854855b86f1210d7353dc2eb12a6dc7013dc677ab3d5814f2,0x4619082284208133964f4089986931d6d7b0e5b36d7b02e1b04a0a0862104228422d1d6b06ee4bff2d5705c360542408c12104108446f8cbec6f8ca50ed6635,0xd2c22fa48143c33de9c07348c41049bd8b92e2ef4e30e9c18e910d5bf9850c3325858f0927cf2906b7e76adf3b662099a265fe6fc217d4fcb0162e84e2308a1a,0x6c0f49111a2b00ba7099c4b8b23734858d719991ec3b376b32bd41a4568ad15c2b2c6317fc5814f13b50fe4766d8191d9b2ab6c4d04a2ff8af6fe93ed576a9c0,0x8094717ee497dc872deb785dd766d41d41662840e8af4038a103a29f2f300d7e9034b08be02980a1f9819df2eec17c7be1eb8cda83a82ccd0f589fff68798360,0xc1a88809844208a10843ef5cbe1382c0a84819884108a108e05e5601388c2286819884108a10838536de4271182505010540c5e33f5be5f79eadae309058ded4,0x9d7355bb8457e9aa26ed9fdadfbf15c57c7856da0d6945f2012005520cc334f1866b92f37325e5f299f7732f2bcea8c812d380e3f9c129c0940bc1d8743e0b86,0xe3103346ccfa5ddb174bdc97c016ae7c9c84e0a8281184410860e89f349c4fdd07d02f13feafd5c170942404c12084307400aa4044f48dc4798b2918d0ec8868,0x8f4d6f5bd80cff560456250de9995889f6319817d7bde2c7d678197439f7a1eb2bf5e16f6694aefe2f2decd27ebd3dc729033690781626d3c59d800ef8b38142,0xa86bae93aacc85c35395dfd5c81bfbd50adfb46dd6fd58af54a997997fb7783a4271182505021041901388c1282810820c8e909c460941408c12084108412e06,0xeadf587985651e044cc8a49aa3f51f856b3348050fce57575be92b5257c2b8afccecf877750fd9d43d19e53eb03dc0a319da80a0356a3597160f4abdbd83280f,0xb7ccb8b325aac1c2609424088110c190cca1b100a3c9a475a37c3c076257ebb9695a4606ab6f36209c16af6f2280839358c3d7d727cd0c8eea946f9457947951,0xa88608820a8075ca96c58d432864138c9f79f27c839f20f2ed3999517da2d32a5a2008c65a0f5377c3701ca43591ed644db44de5bddf7afa6da65a2cc7c6b7ee,0x48de1a553e2fbb41384c2282810820c805116605955caea85a65f5178b4bbdf8a2f16219752d89f7032ce6f64bda4c36925c207b32cc22f169951fc5178b02c0,0x98a0c45d07ac0c770155f37cfd17be7f32ec9f15bf64fdf8cbaaddb27074acc69f78481c673592d02bd649952ee102e1b02a12046083205b70bf261c452aa286,0xfb8434e2ec3ba98a7fa412acd5bb258829d64cc4870ef4ef529e027764f9dd93eb231980fa8ff7fb52ab0fed9cc504a2815fa49314188a2c324c498930c50622,0x9620969334e1c3bd3c2ea6f36f9ccf83f74dd573294155fba71e6567f682559a703e09336700b259e2eb2735538bb0ee8eea1907877891699714b441a5dfe47e,0xa6e99665282abf74e3ccacfed04a0969c146e4cd97b59164b3c5d64e6aa71761dd1dd8ee83c3bc48b4cb8a5a20d38d723f7dcf729c5d8775314ff482504b56ec,0xa2204611022183a09ca5a2161f05c360542408c22041d01b86c0a84811844083a08e1f14d5dabb724b3b080a909d5fdf776629c065dce1c2ef83b0f7ce67c1fb,0xc07a2b43ea862360c05cc0acf9965f731e8bf9f74d287ee2d32b3928ac27bdc67d1c3b2543d0e9b30c940186cab4babbb5660f1105c3605424088106454a1b06,0xcbb9e34f0537918b165a5137db5cedd343b7464922682516ec2abb54f2ad79333776b2ab1793ce10371664dfd52b769bb50acc3f6ef6ea2bc3b23d3735c1487,0xbdbb7f87314328a400428171142404c12084107465ec0dfdb565c26194130482104190708199739f4dbd660fcbcce1c8b2bbc38f6857e67e613c492ca2eb0384,0x7eb9462b040d1a4b3a43adf995816c39ccb6d0e6f6602d32cc2485964771fdc5a9bf6ebd1655dc06f14e1cf88a0c107b5935ac8d27c5d0055f7d4aea96e70fdb,0xfb1c3d9092ab6b398cd66cb78cc4fcd81710c2204430540adaa1d4171101204430547ab880acf9c94ceebe52f29b1bf577176f23c95b927b37ebedd6e3d6fa89,0x776b2ad3ccbf2c0700cff89aa5394128a7282514c504a2e1fb77b76abe1d91e9795c14b6da7d575b6826b7c180898161735913e219941c1508c2204430542de8,0x6472c06644ded5ef69b9f94a187215aef0e3da1463f31fe5c452ca2eb0e580cbe9e28bf5e548df8b2cbb0b635cedd343b7464922682516c0c8adaa7956c7f13,0x408321695599d63914872b212824a761ed64d6f7bce03beaea5754b7387eddeddbfc399219450220140b88a1202609042083a09e81b7f6d44f0986504c120841,0x2c410364ec609c02c8f4164df362c0588cd9019283c392b8b4cb882c0a8482182408321695591d5def4643e0d8b0162336dee9c09fe978156b3882c0a8482182,0x696f96fa58092f0ff411a7d0eb61d4efbe8a8b4ca8fd3753c4e517bb65019d77733efeb9aff33681de637c3c476304f43f93c15929baae65286f9b15b9f2b2f0,0x73dcf1d71ea0cc24b6777e649b90e04929a2b7a84904228d5d88e1282610820a826e034b08bdbbac35804e2282610820a827f2c092dcfcf84c2613d6fadd9f57,0xb9dba90bd6e61d89c170583508c2208430740dd74605c260d423088210c1d1a83de0b84c1184410860c805c2608c22084306438975f600328f3c52dc83d48b1c,0xd63fa96b625882f963d6d68a2a9eb90f6ad67f59fb1b3ac0b02a21822082a0160544304410544cab9715bd8e247f605d27a42214308a0b82c2202609042183a1,0x2a6d599b5ca8d727d795afff0c90510877cee1308a0984410820c80984504c22084106452e0c210c81641ac9ad36b226e7ebc1608c1208430540ebe63eac07d5,0xe9965755b5742fc3c850422e501786c374949d572ae1ba43ae5ffbc030143f38d646e34f4c658ef1f054aa84f332a08676609c260542310811041d0cc0899916,0xdeb7bf279c0be0b86c0a84811020c838c148a71829145f19460db8651811c2504c21041504dc2388c2282809042083a00cb71e34f18667f71b8d717e030f31ca,0x182410820e8bb995d9469ab994f32f5b707aebec9205c360542408821041d1ad243387e960ce1f94a956f980cb71c27e57dc8301e3fb59996eab6b1b59b8c4ba,0x914f19f7569e33ef5b704a30522c06f3102e1b02a2204408820e82979886058151101308811041d17ea18160544404c220441074652a5583240cb7982c1a8282,0x64154e553954e3434e0b86c2202611022083a00b2c2281658451a1a70eb97fe324348a30143f30583508c1208410647df27ec7f5028c26e8251102304821041,0x1a70dc360544408811041d135dba6486917201900c80016363b6b861927370f02c1a84609042083208dc3dc2be1fe1e1b86c0a84811020c89a05c36054240881,0x80f6f8b4056664fb1728e7e9a499bdd72850c9f73b58dce9052282e1b02a1202611020e8d60b86c1202611020c8a9515a2b05c3609013088106476eb7a86869e,0x20843084019913dbe2c09ccffb198fe6eb2a175d2f7e5a80a2edd66e6f55fc34fefa4c34f0d39d20a4518ab5ad28aed2c0e2990471982505043048110c210078,0x9c782410e1250a80a034bc5e3680a0280f6905c1509023088110c1d12aa4b30fdbbdba3249464b7a857a4df9304e128480982410860e8597d709c460941408c1,0x41ef618018463072b197cc2676719d0153eea92ee4be74b22f66b4fedbd170be1dbe0e76719d015f7bde1de978096cd69fee7cac46958e9b68b6d6388afce0cd,0xe2c716f67ee5f97512d150beaebf7bab3a3add9d0e9b19c58e2de38d23bd285c559d9dbf7bab3aa86ca58eda69579e3d7de06403e8194b0165efa9bd7d9b73e7,0x351d874da41c6215b940799fbf5ccf73ac1b90f773ba9f882163b69a0f7f8f2556fc17cfd980be2ff32966386d79773a85e23c804d8c3bb27f71b84da966e072,0x9fbbd452d07f72a526e3a6da77a78e71ef4c74f7cc3a88510a68ace86e7ce83ded34db18396329b9fd4a5c42b7c9256d4fc6eca60cda0778422a45dc87bb9d9f],[0x9198f250f078330ef17f99b3786770b26a63b93f6741f009c1001b8fe57ee1dd73b8fe74055b4da02ff20826f17ecb127a2dc3c3b7d1f9dc7f3a02a5dd9fe9dc,0x27a0f9f7883b745e95a5d9c2a7b9df480503f0dd8fdc0054d9699d37d5c5ba2f278254e1cf699d68406b7e0984404c2204410643f7001533e7674db2d5fe24cf,0xd0156d3680bfc8209bc5fb2c49e8bbfc8edf47e771fce80a97767fa7727eef514b41fdca99890e9b69dea53f0c66e2d0040920e13507bb099a93526a39e12acd,0x3020783ce8033a02b4bc63dce6ec79a7a388b3c1f5c2dc3c30eef8933dcc63c943c1e0cc3bc5fe66cde19dc2c9a98ee4fd9d07c12704006e3f95fb8775cee3f9,0x8440882108894ddd38c1c8a0b86a12044082a068953b05c350902204151a01f748305229c206818f31f6eb980640c82c0a8681184410820e8b4e99de4ff2e767,0x20c8f75677071c64c30ca418ef5fc1361fac7571eed3babf57eaf671a0da8bddc468581fafb4a688e1308a0a02410820e8d9f266cf87f0fb4dce1b82c0a84811,0x794474d749736edca03ccfdfc58d676c41304a1206611020c81eee766a095cc3b69a0f814dd3b6bb75cc9da86ba0e806d99d0984404c21041501304a22066108,0x12c7fde61e9e0c2ea6df64a6908b74373e741ef918e84219578ebd7957f5c66ddbfc9526a04c128880984408820e82094fe1b904c1284819844083207bb9d9f3,0x57d695b4fb7eb7d6e36c098451101308811041d0e745e867906cfe6ecfe5cecfb8f6a3a6f0fda7dbe51a67fa76fdbfdcebfaa6ecfe5cedf72238d0eda682fdd3,0x7ad76647beb3ddd05a5ca6b16df7b81de7417fd1bcd2b19681f]], by decide +kernel⟩
private theorem c97 : okE ⟨9,3,false,0⟩ (q41.take 2) := ⟨22, [[0xa1b048118208816f7a1e87a1793cf8e0c4326014d9316ad6647a76dc8f4ee56cdabe2141b38c9fb3205cb12e050f8fdce81cea36306afa0dcfbd92c3c901cce3,0x1041d182acce200fa932b94eb13b13d3a87e7f9b1043f8e37eab138079dbdd338591a9a421ab94e82e1b02a1204609042084212653a0b86c0a84811842083a32,0x83ef770581508c4208430644c4efbf3acda04253cf91df96b197c9b56e56e22c8dfa7589d89e9d4802afc41200b228da967a796f03a48143d305835050431081,0x4dcd1fcac0a8d9fedcc336740e239a2fc7833c426db00c819e5f7d7627181709824088305404eb5bbadddd7e314eba6384e0b0480908218320f666e499cb01ae,0xe7a1508172c0b5c4c0ad19ee0d55e1daf7684870e63800d0e5eed7725d5819f43508c2204110dde1fef0d42408c42044306441b516313b13b7756ec14c4e1386,0x79c07124ed2bb2dc2db1bf2a2a9e286b9094d084b8975a1e65c525be26dffbf4b2f9367cb4f380f2d9f7bfccb4f58fdb7c5a12c251e45ab58e595c22f27508a1,0x26ca97dccadccaadc8b42584b7e2d6f392c246f3f3e05bfbcfcf81308a0a02611042083a0f380e4898be2b97bd0f42fca3822c87050161ed116d428a25545d60,0xb6f8f661026d33f9d2b96c75b754eaa8b181709424088305411529f8405c2505043088310c1d17b6de05694f80b99d3b0c870cedaa7c254f441df96ee00f8b9f,0x1a1ecdc8ec403bc9ca4bbd8e164559941605443088110c19106c15a56975555d829a523ef7bcdc2442c8a530160d35c2379d6740e2498bf882c1204610860a89,0xe4307e5dab5e2f063ce21282945e2f8be12952036d73c1509013108110419166cd4ce98c213f5419d6effa7deaed1bb0fbf7ab725c4673274be335a6943a63f9,0xe83ce413f7cb0c5e237ecbd4fc9ec45f9760fec9f14a7f4780e3f9d9948369a4fc65f58e92effdd25dffbecea80fb1894335fcf38f82c944fb395b7e4a82f8b,0x5b5c26aae12128c356d8ed37acdce943aa36302e3f9d2994f9a96adb05c350502310841141d0b6c6dce604e0a86821844108a0e87f3a06484e2286821864108a,0x29c14f400225145412192a3f3ceb6481164567e943eb493a17d8f6ce0f3be651ff7aad04ca88bdeaef577a81605043044105451b078a9f1a360f95bbdc418111,0x210c111adb87b04c2284410860a841feaf270dc160d44410c5208430840bf8f399230a67ec7f3a5314c534c864b7b22e3356ced7e599799f680d9c79a02d0538,0x845fbce4e7274b8294951c72a49df5f1fd5386ed5847098450d06204430745ad5847098450d062044307404e1308a0a02621020e86acd59b50b951f28fc26088,0xf312a3f4f728fd3dc7081ae83ff8895951cece943f63a418c24b6268312e56734e6341025eefb670e2b6a757ce85409377694d2874c7ef7bd9d7e0d63a02f56b,0xbc6689cd9d0fff9ed73b3a50fd8c6bc65e8ff47f6db9c796da0f24c6910a0df024d559bb460e1036cc6892c452c21d9a2256b5212421abf41ec5b8b93267b10f,0xd71f8240e36afd9e9ce81da930cd8260e4395884826689e8e841975d3ef3a1065d00982404c4104151ef7a785b7614c5360ec1c53a1ce54bd13ac7c52c83f4b0,0x9038d3e3ce71fd3c71fd86d5b59f8ab4b1c3dc3e2a0ad6a92170911b966cdce1061aa7c7ea1b0d761b4a912540a8b153c9ecdacda2a0ad6ab23db11b8e1f91e,0xb069b151d3da04caf0fe13036b5b0512a0cb57e9f9dc7e06774f134e0a8193a2e3a1b0c1308a0a02410820c819d048b722a6ea6e4557f12d56bc882ecddb5c7e,0x83a3e58d2b06b06fa06774f91e0366c6a0cef64830728c0cbeb1ff7ab497ef5692d9d049f2d89440bd9e70f859289cc8deed5eb5cae1ac1f33ead78bc1ba60fa,0x1f88b03e6f093bde37215a1ddab943dae2be58b1dc75ef896dc8ab22af0a86e0b02811844083230f86e0b02a11844083238417c3f87ec15a1b82c0a846110420,0xb5ebf7f993c00766fb106c1302a1202611042183a389df210aa42afac5e2384a0982410820c84840ef02c128281182410860e8f5b39240580e2fc3f4482c31ff,0x814d9de0256e0c29068bc272be32576cb8c78098dc5c99c6fc04c811ebaf6669b2b19535e1e9b6b8fe1d990f7b23b7d2696af55ba79a43fa31bb56437525b698,0xb8b7e3ce03cb66405b152490fdbc5764b24b399574170d8150902208410740f35cf9e37ed8573250b65c89a705ae260568ccd4739ae386b26ddbdb78214f729b,0x244ddad9f40b1f952f3aba87014aaba3daf9dc7f668825345d6079c07124da7ebdbea6d8a1d08a054828b6d5c92c3424b226754dcc5511c3f1b83769014f1841,0x108a108e27707820667cc82de4ba09dec673016e772cc48de81fafdf8f0d2a6dac0148622a6e6556e55d92c92cbf5753b5c9b1f3ec2e2ecdbfd85c5e43c79c07,0xf93bd9bc05c261541404c820445084654e1388c2a84819884188a108697804e2302a120662106228420de5a4008e1308809844088a0e8c3da1388c0a84819884,0xf43ce6c6e00c6e9b17b1bd83ded4a5f3bf2cf93e1fc3e2feaae1b10e065e1b0de772772238480982410820c84c7a63df96d3ce03892732164566a0ced2faaf57,0xaf2e44d3b068143e335ce81cea30dcb26885c680b2d7a7d3a5c4e8059f36e500426e0363042f5b5a0d52f755a772c0685cd4358170fc0ec99e7e3f1fed3ddc50,0x4fbb3b2d64fc8fe216b182cdf79b982c1e71019c2c8d4d210d5c9dadbc6767082d172aae8d413d024fdb3122c0a6c9da87f23cedfb23cef2b66cb88941b38c1a,0x7c1f9798a53fa3bdcd2959a54d0c51dd79d9f74fbb3b284168ad5c2b1420b45710ae60f72e2e9269fc02304a0a04610820c80287a78dd82ad1c51d2935c9d9f7,0x81c6735067697d57ae7143e0b86a0a08611082283a10fb57e5f09c150d02310821141d0f7190c909c450d03310821141d079ca87038462f11bd0d163cf6c6b86,0x80111edf7e5bd973be0062943f11004c27dc297a2f937754fb3d1bf26fe6dfcb14471a1f967cb2f6d1249a0557ce87df287ae637dccc6e343931bd81723297ce,0x77c79b65bb351e43ea71bbcfc3c41b70d8b5e97f6d7822591fc1b04e0b02a12026110421842247f4f3abd9de817d5dd05d04170982505023048210c21002af24,0x5f17b7b1d94c4b94d9d9011c406148364b09caf884c2284408820a88bf4dbe978b74fd6ae4cb0c80997834cfaba95d358a73cf4d6d215b4b6990a5ec5ed2fb7f,0x14b077776fdbd2c65e2386a1208611022183a20db7bfb83b8261eddd15b82dd1ba6fab7d4dcfff0ce0546cd82c56c9cace81c473a6cadf1de1bcc164a16ddc4a,0xfde87ae3746e887cf27fa9256e76b802d47302b3a77b9a5ec65131d9ef6273b1705dd2bedfd6ca2b09ab5def474d0944408c120841064663cd29b08a81960273,0x23581e701c473dbefadf6fdbeda2fe54a37db5cc4d0c5ba0ae2b88ab5edd370a9a7e1558bfdb99b9855e1558bf8ecf380f2d9fb756f997ddd8698e15c8ffa857,0xd1ba5f749378ef8eefefba49a130ca0a02410820c83ce038ce73f88e3b307e5e64574380048a8a2b8f69ba37411c2609423048106471df1d88e1282811842083,0xb189fd72f1f70fbb23b4ae5edc5b791da5c4109f18e4afdc1c07884fd632fbc152c78138623601ad6320d78dffcf8ba0052ef32f6e6556e457237e2b8f39204d,0x54d2b97b06de7f79fb4b88213e3aca0c9c9171dc35df0bcd627be5b6b6d89fd72f1f70fb92107572f6e50d8dc0eab2349b8f2a70acb17acd78ab0c4f55e86ca1,0x489232ab128a106a2da5d2e5ee5f8819df32145f6786e1b02a0a08611020c8acf59f09ce15909c261141404c21041d0b26760a6e313b7537189efdcbc7dc3eef,0xf5bb0370d835090230882104210b76075f469371a2f0333096208a32c9fbaeed7722280f2ff6d8dd8dd8c2470859a784da1b038c8263189cbdef3731f0e03abe,0xbb8fcd8a5b1c3ec69c60e4562705c160542410c22044108406e1b06a1208611020e80dc360d42410c22041d0c4eddd72f1f70fb8370583509023088107407572,0xa84611042083a0370d81509023088107407505c360542308821041d087d0fdbb83ec6582de5bcd54cec174c676de081cce3e77144063ef41c3b4f4f8522c066b,0xc40639c628bfbd2c912dd95992dac78afca629bd1e225cd7951afaa7c4052cf119f459681d5bbbe2131c56b175a37ad66470dc360542408c22041d03721b86c0,0x88809842183230e38c024c08beb0dfe7e924e6d7dc21b60291e7e81d8e3e7701c3e3ef37dbb274b0b08c1284809842083231b3b3c107fa698bc1d367659d84b9,0xdd0dcfd386ce874bd4ef53fbc22470fbdd92d6f52dba9f67ff535e0e745314dee0ef783a541837ebec2078fcb4166d5082d09f418855ac3977b4c293e1c02e1a,0x5dbf845b7c2075f469371e5ee4eb6ec298a32c9c6d3229864742db94eddb07fbce4e7274b8d9e071018fbd25471b4ef5762656ea0b08c12848098420832317a9,0x71ac26133505e6a425509eab494f1f7effdfd7eef7d0facd4be98f13e55400dc04a393bbb888b8b25d8fcca3f960a3f7ffefff7f864133b22b42edb784eef707,0x383f5ff0478fad4d33cfe75f3505f0ec8b69164bb1f9ad960e990583ee090e1fc3fb838d979f74fbbdee0eb65f8adbe103ab706c461d3d6ee5fbbaca94c103e7,0x701e963ef0bff96969d91882d80e34df6d92c57c9cde5ad2f79bcb54fca9f2a72db3558a784c0a828098840832016c05b3559f5c09d70cd07d25cef56d967025,0x4610820c848059b6b245861c61c06e0b02a120460908208420a4e2c0370581509023104107406e0b0481182420820e80dc160902304841041d05276e0275c3a,0x908228421616089451770ee11e5330d263adaf61cb66daf60dc160941410c42084508434a35e98ddc9729be6fb076141b82c0a84811842083a2cdb5921b82c12,0xe09480fd7fc11e3eb534cf7b9a2efcefdf726860797fa181e6fbae0db5fc0e16bde9c05710ed164b4ed2c41752265bbcc60210bea7e598bf7088e1308a1a0461,0x74e0378c7de17ff2d2d3b23105b01c69bedb258af939bcb5a5f939bcb54fca9f2a72db3558a784c0a828098840832016c05b3559eac04eac6683e92e77ab6cea,0x60542408c21041d166dac91618718701b82c0a8481182420821082938b00dc160542408c41041d01b82c1204609082083a0370582408c121041074149fd04eac,0x89451770ee11e5330d263adaf61cb66daf60dc160941410c4208450845a35eb0ddc9729be6fb076141b82c0a84811842083a2cdb5921b82c1204610820c80dc1,0x6d44c3cfc9f7e77efb934303cbfd0c0f22df6b836d7f0385af7a7015ac3b4592d3b4b105d48996ef31d33e10bea7e598bf7088e1308a1a04619082284216160,0x8f4fb6adad84b0eb00c8194b00e42d21075fff56db703af08349d0fd3c7e3573b4a8a234128a96314128ab6d6da580721791e2b7a06723f248214431b74df69c,0xc380eac7c380ebc24492e1e3e257bdef74be429bfce1032b276a6f7c8198ce139e3f1adb31eae29b8966eaf52d7ffe85df456c7a50792410a21d6538551edc2a,0xf623b2f2bd5ee840a9c068a4e094ea68160e45ffbbbc195492432a924b67fed97b62567781c3202c7c4e562decc9eab95c612081bef6f69071324a9928744266,0xba3c5965231a1dcd8d15fa5dafa4370581509022041901d7704370581509022041901d784dc1dc12e4d5a8d3a34ed2f0d47bc0708195937db1d9795ca7946b94],[0x776c57ef67cf8028b4f9390981505023088210c1d15be6922384a0a02410820c84843d62f11c2505012084106410aa42a82c128480982410860e8f5b0808a4c1,0xe92736a099d914133322926814d63f40dd79f3b80cbd9d81ca052b02e17de694aefe265f79a4fd7b691c053ccd94f0b626d2a9fb06e754fc1dd31878fa3ecbe9,0xbd0993a37a95a675f8bddd1a42cdaf5684df816b5b6f8b63bb4c293e1c06e0b06a3202610860e8c3805c160544404c21041d1fdeb0d88e1304a0a04608820e86,0x9fefecd2f258b16118250901308410646283dd0dcfd3772e874a0f41fef085d43efb128d8a2eda2fd979b7c5baaf5745314ccc]], by decide +kernel⟩
private theorem c98 : okE ⟨9,3,false,0⟩ (q42.take 2) := ⟨19, [[0x75a14688fbcde70c3196ce18c7d81ba71750ee872d4bb9283e0145ecc179de04f9b9d23f482a71750ee95814fdfee7cb1c0bcef025d125f870ef428da983ded3,0xf9846094240481104191277da3de2c0a909da100e4fda1fd7d38740be47a9deb6c1f5d3dc16f72d390627e0c06e8363898033ea2f032e8baf51deb3db3a018fa,0xf5b6b6e4ecaf0fc4d31d148226645035707c8f5e606ed23ef874e084159df0ec90e817f2fa7112ea956e7f702c4b36c6ea41206611042182a380cb9cdb8e1d6a,0xef9ff113d0955019743bee663ada8beb3d6716f56b6386d054998666ae0d951b9c8fcfbb58b6f1e4829fff1eb602a826ce69d6ff1c231e3d570cdc3c7ed2ae0a,0x27c9d797f73cc01f48eba5d6cf7de0b86a6a8977dd86fef4d973db692e7bd61bdebbdb57c1d2f763dd9d2f5386481a3d39c4e31993fbc3caa149d32b5093ec63,0x7541d6dbd69bf65f9739f7615ecee59d6acd582b599c40287e6a97acb9d256a49845733b38b3b8a24745d9c5123a2ffabfd42895d1758029c0a3198b0309ef8b,0x4c2208410841a3c06820e7138c664fef628dca149d2322849f271f7cff889e84aa80e221b4f553bddcfe7ab96ab3fa848975efb60ada17fbdc22d5f5cb068647,0x77a757b4ebcbfb9e63a47523a1d2eb67bef048853544b89e2ddbadd57e1d48914a2f7d2ad2efde7f0305a5a031dbdd81388c1282809844108210809c46094140,0x8eea83adb7ad37ecbf2e73eec2bd9dcb3ad59ab04303388052dcd52f5973a4ad496960ac69f671644785123a2ece2891d17fd5fea144ae8bac014e0536cc5818,0x204151b9014633213bf25fea116a6ae87dd44fba9e97f7253d8c617eeb19398393c1e4814149faa9deee7f3d5cb559fd436e2ddf6c15b42ff7b845abeb960d0c,0x8e7df9df89f292a0e032f47ac0139609b182704ac9dfa53f7e2f19e9b6e2dd0851c11c195822503e48017283ac8f6b204a2338cbb4ad2b4984a662c1182404c2,0x17aaa16189ab6dfd01f48eba507fbef05cad3cbfbfbb0df3dfc6e51c7b1bd6f4cbbdb57c1d2089d514113aa2f4ba486481a2532ecbbc40bf7b14a92748bad27d,0x86477541d6dbd69b92d9d4c4fbb0a92d9ff6d28f4a3c15cace9a050e4fdbd6c5256a4b1b85733b3ff3be966cfa58f91f20125345d600a7028c262c0c3ed422ca,0xd0f220d4f8f3bbfb95a130480988408820c876f3b1436e2ce59f3f432b02292507eaaa10d0c6133bddc7dbd5cb559fc07975fbb681cda1130366e1feafae0f26,0xc56973ee25730c5cd207c0a705f7fada164bcaea22f6ca3dfb94462c62cb7723784d1b1db5c72caf72c5091eb66885dca208c128481102208323adbf74394e18,0xa80a03afb2ea7b70e5a3ee1304a2204408820c883ef01434260942404c4204191f8ad2f3e6f288cd220becba9edf42e593f7f6de94bede1304a1202621020c8f,0xa1f83bb7aedc0dd7bfbe24df40d801e3d6dcec0697b793f8ad2ec34b86fb63d4fa6906f9830ac58efd31d5d175739cb3c5db3a0a1fba5c1ef91f79bc4cc6ddfe,0x1994309825110130881064015483d65d7ed74c5cb0271184408c120c4507404e2308a220460906228423e6183a87505c260904308811141d0d2b4bc2b4a6950f,0x5453e7e60294c784e2ecf8f2fbce77494d4b8be57991c444170902308830543b59b0a197d515c4909c2408c12104306466b04e120260908218323aec95ecfaf0,0xf271587087d0fdae2ebb7d5277b92044a8bd37c49a19206c2cf1eb6900fe37f8ad2ec34b9aa9c3b72b3faaab658359042705023088410c191de37875641d8227,0xe2c38da56b69ded2b69761dbd8b22e97a5fe41d09ce718580bd6befd3addfd2ee7782fe2f375ce8ba5e9754109ec6a0175fb5d31979c76528c096f5b200e20eb,0x62ee579c83b9fc5826764524db40d8c1e36eea5f4f3b8bcfdd8ee762502ebf6501780a128fef01c5871b4ad6d3bda56d2ec3b7b1645d2f4bfc838ab98bdbf780,0x77ca12e763092eb6cf8eb8355c7a1285cc234a9d2f4b84c0a888190422832026094440c82114191cb0c1d43a88c1284831824088a0e8caf95db430bbb2bd9f07,0xb65c77c760bf28c59559cafd500d295eb7cd7061c5d8cde3ae11b77faa04c6a42b056932d5fd8b7dfa3c8f3e8446ffec3c14bc5d2f0903b4c7fea078887de12e,0xd9402dadfadf0a8b67c2b7e855b42018a1f43e0b86c0a84410820c84921f05c360542404c220841084570170d835090130882104210922d67a48ca30967b5d8c,0x1d8437b3dbfffadf5beb7b7ede1308a1204408820c88b90cbf1dc8fecab989a191dd550abb805c160d41308821041d1ecdcd0e500ef0d41404c2208410646e14,0xfddb26e62b72b72276375676a7e855bfe6ef54683bd8c33bd526edadfadf03dd478f5be15bf8ded49621d56f1df994ed7a5ac7750f054d77fdb5802a5d5971df,0x40832026050430881104190130282184408820c896ae9410de1f35df6f1c9fd52007e60fd8c8d7653ea707983bc484a86f5b28ac2640cf371bf7d2dc4472fc77,0xd30712a4147d95f5ef798a8c9fc48b9bf3b6cfc7f77d6b4995771c7cbfb65370ba8201ffd1fb3007ff6017a8bd41302a0a08611022083a25ab6004c0a8282184,0x1144414c22084307414c5302e1304a120661104208420171184511053088210c2100b84a1206611042083a33a4486d162ec40522cf8b38b18355f560e9345435,0xd2414fac0f71651676a0280a9f6260b129f6260b17aa7edec169748ea86ba0ebde63fa8eba53d4ca7f8d847a45834ae81711013088210c190609d076add47817,0x9d6a9fb799b203876a39d479f8b4e8afb231550f4562094915194f140fcac2a0a991140e269d2e2c8bcdd86495bcca878ae2be34fb3cb04478759b38eb0d24,0x1304a120661104208420171184511053088210c2119d034707c59c58c1aafab0749a2a1bd2c1c49f2d1f657d7bde62a327f12070fcfd118fc8d3b95ae5d56766,0x3158982c5ea9fb7b05a5d23aa1ae874fbccc84e253d4ca7c774b0166eabf974e2c3bc2708c2208430545a0b8880984410860c8ef7ef030076b40224368a5302e,0x191dd528df28ae2d3aba32c3cc2a2d3c4b2082109cce970295e6fb6324ad492878ae2be34fb3cb04478759b38eb0d24d2414fac0f702a1676a0280a9f6260b12,0x7c8585709c1410c210c151884e0a08608860a8f989a7028b07e831b636efd7c481c26376fbb95a981aadbce2c013ad53f6f3364070ec153222d89615f5c8561a,0x983408c12084107437bbfd4192303d86a99b8605ef063c943f7ca859c113904a7c273acef58f861de1da9fc212974e14fe2cf427655a653dadaddb4dc375221,0xe0213e7303a6ac13e072d7e09029cd3f39ba1b50d0e042779f789b224076ba7d948b0856584b00c4888a1386811842082a0270d02308410546e16f7534f2c047,0xd084b8975c1b265c69ea1ca01de8fee14d9401d3379c0ef19a3fdf32cd2a10043e2d09612a485ab58e1f5c23e9365039255dd94ca6705aee6054acebf70af57e,0xc8b42584b7e2cdbec33e47d55a15dffaab77bbbce0725cd7585dec163f282a4594207050161ed1196015e34fac379c0e219d962a085f91bfaa781d4f2cab9094,0x801bc5f494400dfc21ecb4360541404c4208410744eb8218ded093f0ce81da33f687a1c6b84367066125df095c251584f54e684f8dfbfb8c5c4f8e34cadccaad,0xa7161946c53b79cf39c5a00d002c40c8be3fef71a7c7f096a00d6cd53f88e2304a0982410820e8c7a784e106f0633382d09317d206c0a8281104208322211008,0xd53fa5dc82e7194a3d395e8978f8fd4d8e71874245d708de2e12e13196a9e0db19eba00da371eb8a3f424c271e8bebbd256b6582fac9659df942fe5a49a50fac,0x2410820c8c6ab70837822e6705a2a62fa4fde215d6ba9bc5fceb5d4dfc32e5253ae083a1ae19d03d2a64f7c9f07f9c613fb81c9f1cb37a9bffdc06b350ceda19,0xea9d5517f205c4509042044306411e978405c1410c110c1511db7816173c540bcbda01dfc5f61092edb47eacce336edf1f8ba69f1f8bb5006b6692fe1388c0a0,0x580f699a3ff732cbc47b1e4e2d09612f422d5acaaf5c23e936417a1aeeca653382d41302c2a7b8c06bc5fe00a8480984410860c89c2c8cc12ed35d5a0dcb88b6,0x5fb058fca0a916215280b0f688cb00ac452aa2eb0e580e269d965e75f9bfaa7b6cbb5ecab9094d084b89756d66e31a79cb2ea862414547f70ae2ea86241457fe,0xf95b5d8aeea77576edd86300d09f1e5cfee0738b888f78d32b732ab722d09612df8b36f814f912542a8aa10aefc950aa2a8426114140482104191cb01c613f49,0xaad5a70334837effbdda9becfb83b82eac8622c148b129f9cfe070c4ae2cb54fc3b3ce174ac7040eef8812ff1718f1a043495e730bd803b401e07310d91bbf5a,0x49fa0c6dcff2c7f12070cce1d4ed61ddf1025c6705d075311d66a720b1b9c8a4341c83b9cfb969bb81605434088210419143b350fcd60cef3584093e09bedf16,0x27f77752d84e759df199be1810ac27a8968858107395698b6f5f87f87da9004800c6083915bbadddf90dca405c2410c210c150e5e0b84821822182a3e6d780a4,0x8cf0fb26c7704f579cd3f39abed4340dfef53d052d92f776c8901dad9cc258dc90a9e61d370b7b8798f0aadee68192303d86a99b8605d1463c943f7cafa0c422,0xac7a6d]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c99 : okE ⟨9,3,false,0⟩ (q43.take 2) := ⟨19, [[0xabb99f381ffdfb302b0a1be1f7a5d30ead7c8277bde600446a4b5bd4ace2c44580b39704c128480904218321a782fc2609424048210c190052b0c85b51bb9903,0xb643723eec555085d66c53814a93b755381cd3809f26c6859225a202cb4912d10c7b1685ba90dc83962ab1529cde6f67c9f2b47cad1086b0b25ad880b43745df,0x984410820c8985cc2df96cb960389270dc2c8acfbffead8e05a73119f7b4595f5bf3ce4be0e064e48ac5f21b86b92f0d0c8eea9a50ebf27cb1b9627ab20c548,0x25c1870ef45b6e9bbd8632c31963bd37398c702d9588e567bd5fcacb5ee20e4061242831143ab13b13e1c6e47121a290aa487121a2f6b86243450c4868a23828,0x2201d57bd36fd7052257a703df33b3f0b3e710f7ff85a72aa1dd3ac58aad4370d80d84405927522c697a991fbce7254e5543b907a0f1de9f8a9b9693a895cca7,0xcecfb671f3887bffc2d39550ee9d64eb16a1b86c06c2202c93a91634e4ac8fde73ce69caa87720f41e3bd3f17c59693a895e1c4ba10e1de8b9ad3b7559287a14,0xe0b6d80b0aa1208621022183a09cce0756eeadd8443aa174c4dcb2f28780b099a6e7f2925380cbc9c3885dcf61eb59280b7a50880755ef4dbf5c14895e9c1468,0x6471b2ab6e87b215edede7ba1bbe549e380a541c3a9c06860fff25ed37222aeb23613ea2864c16490e7a5612f6e48e8e1d1152eb8d3d57aee4da5c06536fa8ce,0x93d8afb2293e76f33dc1d9d02ce1e349716366690b1ae0c0b86c0a84410820c8378de9395ed7cbfb8df1be37ced58464d908a12026082200a499e5e15991c6a7,0x50880d82cdfa4f69a18f285fa70e773b06f6976bef744e93b6e5fc338c1d43a8c2c335ec85800f29b75ede9a93f818ec0a559fefbe5230630e37d7060ea1d462,0x1041d19d1b3a1d5582b0e5f991f74fbbdeccc1a06800b86a11844082a002c1a820b82c2a88621022083a30f8065d188bc62d6d0e2dbe6f91016be1e6214d9f48,0x47be21779081d4841710c22044305411161b91b9d78ac65cc09c220843044680ac33a68f01bd9361778cda5e92e92fc31e0f928e22bff115ef09c26114130482,0x6d706ad60b0de9395ed727fbd0f43d0bc9ebc706cbc1e028f664f314128b91c6cee471b2a87e9eb26d7c46ffba1a3ccb08df0295474d8481a303ef46ac90b31a,0x97f5ce271e93c7978c1d43a8c2c157ec85834f1918371e9961e0749029526961ca93a71a68b57060ea1d46df52b5596faa9c02bee0ea76abcb12fc68b1b13485,0x87dd516a1b882c982c90160942410c1204191ceea6cfaf4ba3c9782a7ce14fe2c993a7ba7fa5806a9b6c0b04a1208609020c8e77534ca71211860592032ba763,0xa1fbe2961dbfd708cfccfa34a9aff3369e11660b261377324780975356143c1283a9c2434b160bdc4604c2204110a7d340cbd1cfe09c2c1cbde39b54f9c29fc5,0xfa178b064f0ebfcf4f91f20c4f64c3ac47b11e981d644a8940898d141ecc41131a28b2513636130984f5beb7f3886d5d174313e08b0d74a346a877fc3bec5aac,0x6c7b31ec2ea1bf109633eaa37db724976b7c09c3408821041501382a1a04611042183a2329bc9a108271182504c12084307458034f08a108dcedba878feeef9d,0x56da4eec591372173e868edc0fbf5cc77cc0ed782c12046090421832072d3728c7543adf7702c120461104218323a895fe56dd6e1cf4aa9f7a31a91dd8eea0e1,0x278339c46a1c7a896ea658db3fb657edafa78f680895514325bdc050bce17f512dd4cb1b67f6cafdb5f4f1ed0112aa2864b7b80a171bbc46ecae9c1877f03bda,0x76c9e9f261b44e97709a70294c6e84474da4abaf1acd3458cf978e59b849e306abd17de9f23e4194605fb22ac6dd900c8044a4b9b405298d27ef4f0eee371ae,0xdf9c0a799b4349422ca1a7b157ecd161d2058dd21d6c8d51aae375262780e1e61549a7b6029d074f67f3f7695afefef45d932583a0b82c2202611020c8b346e3,0x4408860a89a3eebb1460a4508c22044304456f81e1e372c72c3efa4a79f5290ea71829159ecc800de965b8288fbbf61d74d24d27ec2d24d029c263c856f75dcb,0x9b29c80597b01060a45b56176c053a0fa3fb9f702ce96e5f3c5e7039147e8f353ebe2ce58b737e0365fb3d9970dc4404c220843064234ecf633d9648d3888098,0xf664eb9c6b022a6acbf33f325223871169bc768663bab7ed859401c1f4adefce3ee7dedb17ce4b8b9f23682dd0b9611655f43d0f43ef815ce3234ecf60a94d95,0x60542404c220841084570170d835090130882104210922d67a4d9b0c259efa48cb65c77c760ca68c59569cafd500d295eb7cd4061c5f0e7dec70598d22cab4ea,0x91dd550abb805c160d41308821041d1ecdcd0e500ef0d41404c2208410646e14d9402dadfadf081567c2b7e855b42018a1f43e0b86c0a84410820c84921f05c3,0xa3c7adf0adfc6f6a4b10eab78efcca76bd2d63ba8782a6bbfedac0152eacb8ef8ec2b959edfffd6fadfcb6fdbc261142408811041911762cbf1dc8fecab989a1,0xb101f803f63235d94fa9c1e61cc22425437ad9456136233dcc6fdf4b7111cbf1dff76c9b98adcadc89d8dd59da9fa156ff9bbd526fbd8c33af9376d6fd6f81c1,0x50403ffa3fd4100ffec02f517a8260541410c2204410744b56c00981505043088106404c0a0861102208320260504308811041912d55be086d8f9aefb78e4fea,0x10805c250903308821041d19d224368b176202a067c59c58c1aafab0740a1aebf26254a08fb2bebdef315193f8916dde76d9f8feefad6932aee38f97f6ca6e17,0x63fa8ff553d4ca7f8d847a45834ae81711013088210c1916a34ee83b56ea3c0b88a220a611042183a0a629817098250903308821042100b88c22888298441086,0xcac2a0a991140cbe9d2e2c6dcdd86495bcca7685715f99d9e583b8eb3671d61a49a4829f581ee2c84ced4050153ec56d894fb13058bd53f6f60b480fa86a67de,0xafab0740a1bd3f93127da47d95f5ef798a8c9fc48196f3f4463f234ee56b97559d8270553f6f3364070ed473a8f3f169d15f6462aa1e8ac412922a329e53cb0f,0xa994f9037cf7d3b54a05c4404c2208430640d561384611042182a1d197997fb77802711823048210c1905314dd23204e2308a0982410860e80343e7c59c58c1a,0x856233a5c0a1b9bed8c92b5249da15c57e6767960ee3acd9c7586926920a7d607b814933b5014054fb15b62462b13058bd53f6f60b480fa86bae9f79990c3aa7,0x547cc4d3814d03f417731dfb33e240cab1bb7ddcad4c0d56de7109c154fdbccd901c3b054c88b625857d7215868647754a37ca2b8b4eae8cb0f30a8b4f12c820,0xa99b860649063c943f78da7044e4129f09cea9e563e1877877c59094ba70a7f167af032ad329ed6d6eda6e1ba910be42c2b84e0a08610860a8c4270504304430,0x8534387edda9633b3298acac1dba9f65c61290acb07f0c4888a1386811842082a0270d02308410546e16f7534f2c0470983408c12084107437bbfd4192303d86,0x3a66f381b13347fbe6508004010f8b42584a9216ad6387d708fa4d940e497a4d94ca670608e6054b4ebf70af57ee0213e7183a6ac13e072d7ac98ce69f9cdd0,0xce0671cd7585dec163f282a4594207050161ed119612c1ff1a7d61bce065ccecb20bdca17e46fe103a9e59572129a109712eb8364cb8d3d439403bd1fdc29b28,0x821041d06f900431bda127e19d035a67ed0f438d7086ce0beddf095c251584f03436c6fdfdc62e27c71a65754b722d09612df8b36fb0cf91f5568577f8c37bbb,0x5b869f1f8bbe05ad9a4857886e0b02a0a08611020e8e9e13e59f2c30c0c8a0b624c5f481b02a0a04410820c88844022006f17d2510037f087b2d0d8150501310,0x7ea6c738c3a122eb846f3bd4f5c2632d53c1b633d7401b46e3d6e47e84984e3d17d77a4ad6cb3bd64b2cefca17f2d24d287d6538c8ca3639dbce79ce2d00d709,0x62fa4fde215d6ba9bc5fceb5d4dfc32e5246f90041d0d70ce81bc5327be2283fce309fdc0e4f8e59bd4dffee0359a8676d0cea9fd2ee41738ca51e9caf44bd6c,0x5c45110220443064112d78405c43048110c1506adba0567cfd502f2f68a5e326a6ce976f23f5667137eb84adc34f8fc5d1f535b3490af1d55d3c25f8ec905b0e,0x547b11ec7938b42584bd08b56b2abd708fa4d905e87d26ca653383011302c2e7b8c06bc5f170542408c2204430644e164885e844f755b59bc45b7db637365f20,0x16215280b0f688cb0960fe22955175872c065f4ecb35e542df9be91f65daf655c84a68425c4bab6b3718d3ce59757708fee15c5d50c4828affcb01c03347fee6,0x8aeea77575b2d86300d0db1e5cfee0738b888f78d32baa5b91684b096fc59b7c0a7c892a1545508577eb928426114140482104191cb019913f495fb058fca0a9,0x1bf7fdeed6ce36cfb83b82eac8622c148b129f9cfe070c4ade753ed53f0ecf385bc31c103bbe204bfc5c634c43495e730bdf83b401e3ffa910d91bbf5af95b5d,0x18fe240cb19c3a9dac3bbe204b8ce0ba0e84c4759a9e226c72470d0720ee73ee5a6ee058150d022084106450e96a1f9ac19de6b08127c13be6f8b556ad381998,0x53cc666f8601613d44b442f003ba995698b6f5f87f87da9004800c6083915bbadddf90dca405c2410c210c150e5e0b84821822182a3e6d780a809fa0bb9cdde6,0x82681bff6ed4b19d990f160e07686730961b82c12046082a08571e12ace9b85bdc3cc78556f7340c9181ec354cdc30315a31e4a1fbfbe8310889fdddd4b6139d,0x2b1e9b633c3ec9b1d45f8ce69f9cd5fe]], by decide +kernel⟩
private theorem c100 : okE ⟨9,3,false,0⟩ q44 := ⟨18, [[0x888772e90e5eff39d912187a5bddc0b02a11884082a0821d5d9547ebf7e9c443bb8d02c77a67052187db4c016054231081054104bdf38ba870ef4aa6a99413d3,0x3bf4ae068bcfdaf557d3b2a04aeea7015b2b493da235eeb584d79b4f5dcc8187578357faffaecc961a5437e9da5e5bf6ce0a4a70de5934fa329bff0a9bfcdf53,0x450642ebcc730e60ef6be530b3293b61c17250dd6c3b9ce57d6bc12ac96ff448a55f99f99d0d57c8e37364c9f8dcb4bf916dadbc70fe3538a37e37cd04f8b795,0x44308a10805c261943408c42184508419c2f384c8d1de5c82c863c7d902e130ca12066090c228423abf576ed2ddc97be33af951e035ae6e251ff0981510c4208,0x5c1f8f9bf7f286450494e8e1382c22026110a0c809c16110430885064082464570341a57c10dc160504308861141d0230c2aefd38f19cc2ab821388c32828098,0xfe891f8be2f8b6449f284c8279e5304ac135287ee6fe891f8be2f8a136ea0e1f14b6e8f5ea5b64543cb7b81baf2e3962540a8b3904e1308a09020a8165a86d27,0xa3a094267c5951d6e8e575e37c6f2132902ed247ffe8253494cef299687505c1505043084106463c270995473527f4f7174f35f03cb62b35463f1742466ac155,0xb96fad025e891c0863f31fe3745791e4b2c93b5259c2287a1f43f6e1ff4bcc16f2de78fe7c5bca9c5f82068bcde585050ccf09dfdc4fbdcf73dc1cda3a7df04,0xddc769bf12d243788c128480904208322d25fc04174b09e0e92eef1a702f8c7412bb02548dade849e70523aa20bf19064fdb023a778639ee0e42a27eff3937aa,0xc4ebe7ebf703bea4ece62eb77aa02c0988408820a8b7e46f5257a26f0baf8decf1a5da48c7758e79c8b4dbf97c07db243805e6eabb8d540bdc06e583e7262918,0x24083a0855e5ace9c8270984504810540b2da3680969c0fcdcdfbe64aa0e282567f9d75e6ce26f9db4f823da4bdbe08c8bda5ed5f84a1202420820a8191821e8,0x9fa3df399df3de8918bbf364493ac84d393cf59dbccef850fdd67a2462efc849822ac291598fc6af522b31f98fc271142404c1204191cb7ba301384c22848098,0xa39721272c2ca8eb7472bac654e99538bb481fffb96d3c7c9def92d0ea1384a1206610820c831fa06a49cc7e301a594527fe3e67fc781a5945f03cb62b35588b,0x85f839102d520af9cc1a464ffd997ef81ff54cfc0955f28b1f2313fab5ba2c5dd6e02fa7f4f1742605414048410419186c1fd7cfd191c00c361cb7b44392cb56,0x504c42041514bd8be472290c865650494fdcf7068b7fd1204c2204608820a84921e705210ac845e6ecebaba73a7787ff5617adf5beb62304a1204408820c8b14,0x59081b269f377e8e46b87f7eb2450b174872021308a1204408820c8d912257dbc2609413108105452f621d5def472b7efac9142c3533e7fa670523058b6f0982,0x283a064ccc817058440cc42084507465dba3a5c21645a693adede07ec569c0a5ec5cdb11a25234cbb51a24431c8f7f06aff2f01707a3cbb6fdbf6f2dfb14e0a4,0x302a2182408323dbbdbb2b8e3b3faed71c7add2c3341b688d97c56318e8ca1f71eb22b33da7119fc77941384c1208619082283a32864f63b42388c2204609042,0x20860a86e83208c120460908218322bb5627d1184509023048410c1d0e211c4605063048306411adf17d7c7699b45fb6220dbfd25d99dbd4bd64a656ffb704e1,0xe87d2e4926fd6e931b3a6fd349d6154adfd6f8b726349d6f6f7541472a5ec5cdb12dd383ff40779cb92f68cafdb84519013048410c190321e774327484811824,0x81f49cd49af0b7ddf5e58b9bb79efcf619b2026bf8cc28e6d329e1cb293deb7d362dbdd0e9603807036f60336929c0be3bdc8accf6adba115f271bbc5fb2ef43,0xd9d8bc270941404c3220450741057b74f03e9a4f0ab5be2f3a8dbbf76f7748e9706f7b11546735903e939a935e16fbbebcb17376f3df9ec336404d689990c5ac,0x7317e9b27472b5871d430937b9a72aaf29f5159220325dbd220280c276fdbe2fd033b6651b34cf9de711f0b2402cfc8d30eaeda1384a2202611042283a18bed4,0x6742b6dcfa9b6a684c128480904218321ee7c1d21304a1202410860c807758641668dda011bddf8e7a391abdddd33e9bb872ea1280a036c5a8ae90e491016dbc,0x81aa72f1f755d0ab6eb97beb128c1c8a51839140f691df6f959f1bec6eb6acf8e57d9364ea248742478ee182b10abb9da95eb09ec1ce887857bbb808126dea45,0xc6eb6df31be697d407afdfabb95dc32a94c159ef3687f77ca1fddf04709845050130482104211684e1308a0982410820e8044a28bee1f6edd36b0bf66e198bf5,0x7fee5b567acf8ec9b275155a749d270c773339c3b3aeb1ab13713744a11c461142404c210c1d0ac2617b841929a281471375430830ed981cbb9bb9ef7cc6b391,0x1d9364ea2ab4e93a4e18ee667387675d635626e26e8942388c2284809842183a1584c2f708325345029126ea8626e1d898ff84c3901217b5d3dcb3d74f7373ee,0xec0346f468fd0944408c220441064739a77890ee3cf95bf5157e2cbd93fde016f9334c3877a36e14c4614035098720242f6ba7b967ae9ee6e7dcffdcb6acf59f,0x5455cbd93fde02e84cf10e1de8de5531181814d69b9c91efb3a1f174f30d91e05380cbd9fcef9ede73ce7256849f9e9de243b85ec9d616fcf6823611b83f383f,0x814e05a567f38f1f9cf39c95a127e7a77890ee17b05ec874f6823611b83fb27fb00d25a9a3f425110230881104190128881184408820c8a77890ee3cf95bf515,0x1844082203120a288fd055d18a79b3eb20c3e8592f69f773aac2db2f02cac7be5aa7c677cdf27d2f3df5380caf9c3b24ed328f5d35a11247bece87c5d3cc3647,0x3e75b7599c8f9da70248c383b95d369c06f2cc24f39f40b113eb534236a03403bd9174669e12f696888e1da2a91b61e4160d0220841054019df37c37df5586a1,0x9d6dd19078878b3b4e049187809c368b17da35f33ccf606fc78c9c0dbb2749c909a56ddf56db71a5e106ade1d35ef1a7b1b1f85bc21b7b4b6d6db81b764e93b2,0xd2902374d2982070e7687873b20ba57e2a4eebaee4c75de9e11f6bee0f895695567c8c77128e1032be6edbe4a0b927cc0e3c9aef856e0cdd537bf6dd93a4ec1d,0x3a03404c22084105405e69bef9376fcd33c7aa67ef16c5b97463156d50cccdbb2749c0b86a11844082a3846dd6605c160d42308821041d1a83c23706c461e37d,0x6d4ced093139ce2839721bfd04de4270967e2b19cbdcbfdc1c83fd9c75731584bd8068bcc1b778ce6beabb274f23c066d0f455093a2ab180b02a1a0262104208,0x9e4cf62d1b46ec3f1e8c7036ec9d27242e11b77d43edce11a51b11870eee943db78446c7e36f690fa1f7036ec9d27647a736ea81c8f4ece8275c383bf943a120,0x1527787bb995e1fd2d2d6b1ce9912ba7d56f02e9312b96032ca696397a8b9171fba7269a88b7066ea9bdfb6ec9d2760ea736e94c3c43c54ece8275c34fb9699e,0x48106408c128481182408323e29f379447ce404e136d30b1b849e7efe2c6be283b0982509043048106408c128481182408323e22df12b9875fce41f029d8756,0xe969d34e501d068e8592f9bb4043690bef1569d225eea6dec8bdab68b7424387c40f7c8c74217cf86e5c8490931384db4c2f92a16fcf688203b9c10982509043,0xa297d3a253bba15129d0f7ad1969df236e94d659d3845d0b1a0e84c2613d6fadf39e73ee5b3ee9f77bb274a58fe4a3093121c1261c18fb26b4e3ed9395e88c34,0x959d5eca370583408821041500b02a1a04611042183a37cdf287f77c0842384c1282609042183a2c4b4e076fce0effcf1c24fcec20d8cd3a30c4868b8f5dc661,0x2d0921204611042182a3fde01f783beb7d6d9a72f0246350261142408c12044107404c228481182408820e85d174c41580ac22ba2e8e2c95a40861175534b6c3,0xe241b34dfb3b8fed9b711b50a462edb2bb68270984505043048110c210332a0f64b6287cb53d253fe76d237a50c9f489a2778eb95afe29c728166e7d9364b65d,0x6e7395dd66eb3adf5bb54ff9ec0de7c3d7ebe128482184410860c869d971fe3a3ff9fb84e130480904218320270982404c410c1901384c1206611042183a3677,0x82509013048210c211b3da248368da31ddb388e1304a12024083238ee3ba3bba002384c1284609020c8e3be3b221384c2284609020c8b6caeda9f4e33480f64b,0x306436ed89b4b4a0a4d4c5240abeb80b04a1182420860c89c8d0b3e441503114f0820c6cf1745d1d1eba2e9920542404c22084306404e1304809882183204711,0xd05c2609013108306429f351a505c2605013108306436ed89b4b4a0a474cef5b0f3deed0a28223f5329fc3856d05c2609013108306429f351a505c2605013108,0x1b3ee4482fddb767bc7b00550db9384e23b7db6576d04e228282182408860e805e507b26c8979d53d7fd7dbb305f3cd408228788f3deed0a28223f5329fc3856,0x9c261142408c306436eedc84e2304a0984408820e819b8872b49af143c634d61e2e4e8f5545009c24048210c1501384c1202620860c809c4609033088210c1d,0x1182208320271984505023108310c210099c9145bd49a4dc02e0b06a0a04620860e8e856d91602e0b02a1182420820e835e8593ff7f27e414c0c19e293b6e6d1,0x8c4108a10860f780a5398143a3b473e16a85b00b04a0984420860c820b195b80058df82e0b06a1202620860e8e32abd90ac3819537d9e29e222c162a84e1308a,0x6f8e04750982504c221043064179f9dc2609413088410c190c22d880712b6cc0991914133122ff88e1304a1a086310222842311b04ce48bf33a01388c0a82811,0xcb233f6dc9c]], by decide +kernel⟩
private theorem c101 : okE ⟨9,3,true,0⟩ [initEqs ⟨9,3,true,0⟩] := ⟨7, [[0x3e56d938165131d633d3793ed00a929c39dd50e04380210a77ba74e5a723f44f6835a3ef9fd0efec7014b7d17c402a886081dd90254b35bdb18d00a9f18142e3,0x12ffc32da0c7830523e06f28247ed02e576a7f52fab74327bb763fa5c050d0e14ef67767bc6ac9dedfd729c9ed074be7e3568117dab943605423088110419115,0xf0a704282a0ad002c0a8682182208322d05a0058150d04304410644ca727b4156f9fdb3845f8db16444cedd80b554fdb41def9ff7da07cfed3938bd5cc007a0a,0x10dbaadeba14e038807de05674e14e0840904015050330882104191ef354b111ec63ab408fdb44e0b02a1a04611020c86c26380afeef17e8b015923ef02a3875,0x330882104191ec29ded8cd683eeada099665b4198fb6d01a517ef916662662caccc5f28481a0b3ef746f2d02e5b400b02a1a04611020c8b5368bed4df7d5b00e,0x2e50d81408c2204410643fae56627b45f966f1d443a058b20f028ba7ec268284a3fdd2d022fb51f4950eff98ff4df574f3a02a7c7de050c0e14e083cdc015050,0x5cabfae53028bd988854e4ecc4cc4cc4727a08581c0a2d98ef2120ff6d07ab964bd7298145ecc414e4ecc4cc4cc4727a08581c0a699d8633593bc01d98ad0331,0xe373e342ecfdd57f5c5d5fb7f5c16a5d82198327510e9a5c24b809f7f5cb756d05a619f4df6829ef572cbcfb3533c0b2898b819cf38538210a737883fdb41eae,0x29d64e3464098450901308410645fd2efe0ea82e14de7274eead6c9ce4e9ddb401c860c5f01c97f5cab8b416d3d7e6fb403cdfae5e87ec79d0816533f550df4b,0x2c3042d8cf25fd72ce5b40ef4f5ff3368079bf5cb9accf5287358059acf80bda09ca353ae5e197f992ae6488927ff525aba20145f3775438d9029e476214e084,0x1184410860c8f9d5d16b775a6af58830622930525ac3ad5b655498bf2a1936c0517ce239d4101f6b3853f004171ed05a8bc2a4a26aecaa2ca94cfe054ee9381c,0xa1302a1182410860c863930a9775af5b75a4aa4dadb878bfd6b4270984505023088307404e1304809844183214bc0a1d9a67d0982511013088210c1d1560b02a,0x792feb9672da077a7aff99b403cdfae5cd667a943f6059a4f80bda09ca353ae5e197f992ae6488927ff525aba2014d7377543a4a2e051e8ebe6ba14fad8c9ca3,0x323e757459a5dd69abd620c188a4c1496b0eb56d955262fca864db014d7388e750407dc4e14fc0105c747ed45e152513576551654a67f02a7749c0cae18216c6,0x42183218e4c0e10422eeb5eb6eb495482e1e2ff5ad09c261141408c220c1d01384c1202611060c852f02966699f4260944404c2208430745582c0a8461104218,0x1c272da0b40b96df93f85ab89d6ed098251101308810643f81f02958709a0a128fbfa5d57111f49497e63f5d5d3ce80aab1814a63853eb632728e84c0a846090,0xf6c50e85a1aece6ac2aee11a814d839ca6bf6e80a359f0d6f6d0fbdb682d5ca6f7f5cb4d54f3963aa6d639639639636b2728b7d8145b3f42509043048210419,0x1d00a2cd703a0145341775429e14e6f32e82b416ae5b40ff4f7b756ae9e752f18e2dd0fd906084573eddc10a0b02a2204408860c8c7]], by decide +kernel⟩
private theorem c102 : okE ⟨9,4,false,0⟩ (q45.take 4) := ⟨21, [[0xe17211a06e40aa9ddeabd90ecd8bf973a07410fe20982509043044106457b9ef794ee341e3f484909ad8e9ad3d9acd678bd31f8357a3dd657b80acc9df815473,0x1385d0a32269efbc292f0583508c210c1502384c1a04610860c81d055e28a10a05144809c260941304821042116a4540944a281289457e9dc9c41829140ac99d,0x184408860c8e648ae054ccd079a4e94bdd009d9764ab040ac61fb7bb77ad706c578104a1206410820a8a6fc4ba3d8f93ba8ddb7f23e23c8f39535a7b359ae6b7,0x42182a12bc852f4bd88271184509033088110c211b7fcc1388c4284819844088610816f3a0769cfdab6537827bc852e7b8ae142711424088210c19116138282,0xb065cd92a2304a1204608820c80cb3877f0916c8dc5ddfdf607b6e9ed2e760d58f775327a0701c72bfdf281705423088210c190e817090220843054621384811,0xbbf47f30ae2fcc9170df9b5679157854812f769665e89332303ec66e3d06d83d1b82b91acf22a9025be07bcef43c2304a1206610820c899e67569c414a1da0d,0x1384c2284811022083a2ddd881adb360404f95d00ae69c8fec02e1b02a0a04621022084232b70a8ae46b3c8ab59da74b3a5304e2304a22026090420842267e27,0xdb757ae3fa1e5b7f23a7739cdc8c78933435134c45742b5bcecfbbaedceca7739c584e752ffcb9d03a087f1657ae0eee1b9608900a2bcdcdd9df69771565852e,0x73a97fe5ce81d0a3f8b2bd71216e1b9608900a2bcdcdd9df69771565852e1384c2284811022083a2ddd881b53360404f95d00aaa9d76e982693069bf172c2bd7,0x45702b566ee3498102602726edb257280b021d76e982693069bf172c2bd7db757ae3fa1e5b7f23a7739cdc8c78933235134c45742b5bcecfbbafef653b9ce2c2,0x82509013088110c211fff304e130ca1202611022184205bce81e1f3f6ad94de0f326f89cc8af108270582509023088210c211d409c160541418c220443084732,0x23717710b322f6e815925adb5e65d4c9e81a9f1fbfbe502e0b06a2184410860e8740b82c0a848118441086108c4270581509023088210c211d44b1bfe7b42709,0x8470effe5019d0dff03313a8efccc4ea51dbbb9c2d3f642709825110130441074037d93c9beaa2ddf75f17773a2fd05fbe2be3e2ac0fc24939877414829c245b,0x5d9d038627ed35909a7c5ea6dde613605664d3606cec3a7f2c1d4896f3fcbb45dac6ec6eed6ff8c2961e0e5ad1969c27118251101304811042100ba1cd40f8a5,0x82a05702b767ac79d9eb38af69f8042705443088210c1902bda7e9609c1510c22044306462a7d048443c416c14199d3cfca6f280467ea25bf5fe7b73a39eb6b,0x31e43f8b5541ff10c8320c9f17c4079dcc0b169e4b3b56ca66eabf6c277fd7ea25b109c1609443088210c1d1d4b4fc5709c1605443088110c1d1fe0b02a21844,0x79fabe9ba55b8b781d805179bd20502cac7aabda2f37806d05c160d41408c22084308436b6de155b6ad5b9a397adc09c261142404c1208430844c9758bac5770,0xa66f9536e2b21526fc2c6d403563ada806c4b89d74a0f740a619027098251101304821042101304a2202609042083a018bd1bd84e230ca220660904218421fc9,0x822084202809c460941408c1104210081b4d758bacfe5063ca611b098250904304410647b9b8e6849dec9dbc2906ad4390ad5d3c445a2f6e419599ee7e6f0775,0xa69f48eed102d21572cd991e060170d81509021041d1e9bd4101228cb8b61bff582809c1608c4204430740e7e43fac3ea8ae099d9140369228501388c1282811,0xbd83b35377b1ea83c26094440c82104191f1046d74dc737004ede1483563416b4b57e3fc5b9c245edc82d1437b379865f6c170d41408c21041916845476ad363,0x5e2715427821d8ff2bfbadb37516178f99ddd789789ab5bb7dc9c4711825090130881104210bc42d83ee03193e2098251101208410640c8e82f68236327b7bdf,0x7c5f101e77308c1208430440535aba160e83a0e8a6b484608c2208430543bb1db0589d0a5dab4ce079e8ccff7c7ed6cfbe01a93886806dfd6dbc277eb6b4f727,0x54bdd49ea4e7dfb1fce6615c6c7f91d1ecf5b8dc2940a8a527f665ea13df0fe219064f88460942404821041902304a2204619042083a0260944408c320841074,0x854af136b0a97b5e28b09c4504c2204150c2bac0929a2dfd23d32f50d5146f7d33382e0a8282182410860e8ba55b956ebc3fc3d6f7136ba46d6d1e02cac7fdf8,0xc228480984408820e8b14dd9fca15bc0fd6fcd2959a06927cc320409807fb17ccc05bf324275ec714fab3eac26c3205344c0cae9faa0b806f9536ccf57fdffd6,0xb3f5f886497211bf5ae3aa3783bad399e67f4f7bfa37bdcf7756f3f760dd7696afe4fbaf6be81edc9fc479fe24b9e3832fab16dd85b6d2ec8090238889192288,0xf7d47a43f9419151f4ff7c7ed6cfbed007c7b3c68070a86b2d695a517b42dec8165a4509ef86a4a9bc5fecbf4cf6a1fabb78022db35caf0ff6ee9f61901f83f7,0xb861c6e359543fd95e249445745a9e3cc89b7207c0cd017b0766a7602709823048210c19065f7cb5aba160e83a0e8a6e6e05c2608c2208430645bcd85b4a059e,0x1384c1286811884088612804de48a49a1404e0b04a118840886108b4036922e1ede30a904a28300b82c0a88809842184238d028ee67ac99e6703c6a611b5d24b,0x11b84ee1871b6e21fecaf175d8965fc278ff16e55c4db9032c876aba61989560b86a0a04610820c8881151dab981d34bb83eae5b104dac8a0995914136b22850,0x10415087c3a231ccfd97e5d64cf3393c43f301304a1202621042183a3aebfc4d41221304a1204608860c81985c6ba01dbf34b9bc54260944408c3208410747c4,0x157daed471a7d176274ee4d2894ab360fee0599569be4a969be5b16cd3cce04ad5cc81388c2284808820c8b2fb2f92c03bd41c3ed29820b45b2fb2f05c360882,0xc46ffbe04a8b61388c22848098440886108035fc768f48c883f8e0d665609a69e99572b6a2d8ac7b11d2c605664c0b169f39af11c2609412041518fb75b71aae,0x972e21382c0a04611042183a1fe07ff767eb04e2284808820a881f84e1308a1202611022184201fbb1db95a1e87dcca78c328fe21386a0a04611042183a1fc5b,0xa0160d44408c110c1d15612a21144809c1510c2204430740468c45c2540544228068845040a262dcc9498da8b7e7fcc9c40a8e9ae96abc57842ee0808dc69a7,0x4e3202619022183a028110130481104191341404a2202609022083a17dc07164dd19ca3f51fd8d9c928894d141811c260d023108210c2101384a11042182a2a5,0x822f145035328a448611515802aa1140544228151b31c4440e8a3887620a11142805825090120843074458500b04a3206609022184204809c2408c110c190240,0xe3101a994505c161101304821041d1dbb5280a89450eac4f5612a2114b984a80a884508d488a08104deea4f2e8e2a3c1384c1a04611042083a032522a6f645df,0xd44304821041d0757d46e34d3c69bea93bddf40fc270984504c2204190e2ac0fec40ba40fa4d202b727231c0845cbd6928fd47f47658d8b72e486515bbed6ab,0x478170584404c10540901384c22888098240886128120170984511013048110c2500b82c2202611042183a06747bb75c104a2815233db9fd67bb102699305c16,0x88210823723703b9c7bcfa322bd688b78f1c732572bfbdbc20345060170d815090130882104250b080d15e905a2b92094585602e0b0880982410860e8825467,0x39e9ead9c8b768f034ee2a8221837427196320195b3c13e909867043858b5359d0fe4f6e00f34f3dd3d865fbc91b84e2304a09844083227ba1388c1284809844,0x305e3533e4de18679c4bb6f4f782c12046090421832166572ce7a74a56846ac2384c1204611022183a3fbed59ed6a7fefaf15ad580e0c1cd54efd099e9eae576,0x88d16df556d2ed29222345204448b4bfe2b090aac062304611022082a15e015d139fc13827933f62d9ee8266245b6a4eb9459fd72b0aba6e86fe57ac0d6fe565,0x48410c2102ba02054524d04c8c8b6f65a0999915230322926814773f54680d07ac14f1a69e11c2408c12084306405d9fbdb701f4935cbed3de9a034faa34044,0x6402a36735dec8fec021c010bf7b47fda7bda371e7d551bec2d83d55b4bb4b79fdb4bb9d846e06760f79e562bc20414fca4e06a65178d09b14bc471182505023,0x1510c1208430645b77967ab09c1510c12044306447711603fdad70b60a24cdb5997d0c8d82d32feff3db4bc1c0b75bfb894b8195b3f4d2e9cb68bdaf564d03bd,0xadb96b67c63b8452222e20548cc0b229adcdfeae72cfaba976d5de22f10464445838b6e08c888a1382c0a88609022183a05b02a7a7adcb3675cb6dde59d1f09c,0x35112aa28302384c1a08611042184202709423084305454a1402c1a88811022183a3bc2944228901382a1188408860e808d148a00f012884500d108a08324c5,0x183a2d82805825190130c8110c2102404e1204408860c81202719033048110c1d0140880982408820c89a0a0251101304811041d0bee03312710ce24d24d71b0,0x8a08014e7f70cba38a8f04e130681184410820e80c948a9bd96d7e08bc5140d4ca293dfee025508a44a21140a9098e22207451c43b105048a1402c1284809842,0x99792efd6112234525d3b9808919a294cdc25c194c1f7bdbe3c29f27cac96abc2f5a50ac74c38dd4327bf71b0934936d26d8054c22935b4bab53826664508d44,0x3a101f9a828b4045b07f9820511f2f94606459965d88aeccb11d60aa68c771aab440e659820d0470582410c120443074034e94a834e1382c0a88608820c89df7,0x9d50197c9db09b7ba53d8a5a659de296184888b071fbecff9830915159b8110918195b3348270542408c1208430743aaedd7eeaeb4b8fcc1384a120461102218,0x76225abbcac1c72c1384a1204609042183a00b969cb7fc6da3f7cb0545233787cce32ad101a14340ef69e84e2304a09020a8e58d555fdd0adb75b733916d5d06,0x1208430747e67efcb01f4335cbed3deafaa69d0d5f57aea5b4352d130fb43c9688a1b03f0836062304a1204608820c85d00adc9c24270542408c220443074445,0x7388dc0e541ef27cae8d00602939bd9c684d8a5e1384c1284609082183a06e5c106a2db656df55b52178c1c8b6c053bcf4357d55f57d4b53c69a784709825090,0x7c6b5c7e4f68ae01ef09c1508c22044306437400cf7f3a16df4ebc1282444302a3a70f63180870041369ac47fda7bdded0f3a1bbdab7896d0d4b44c3e5da4b44,0x413eced8a43f973a1384a0984408860c80cda87ebe3def115e3a5874b7469d00ef4ef73d21304a2202410820c8ce84e2308a4202609042184200a779eaa69f7f,0x68e7418ec1d367b41304a2208609022083a3e22df0469478252ba9ec258085b784e32fcaf93e502e0a8461104218320170543408c2208430743a0408a516e957,0xe2a7fc72d5793260028ba717b7dbcd815483617b0bc4f799101a1ac5732fe38a150927e6ba16fafaabaec0153743a6d8540c3f98bac09c261144404c12041d1,0xa7f115dee5829edd2d77b0c6c6053c260944404c220441074674271184521033088110c2100535cc0aca9f838c1802d8ed7f300d2ca2ce615e7e586ce2be5710,0x304a2206610820c899de811cc9a9fb7b004eaf7297b03bcef4d9a03409b9c70b4b7253f3ac103f09c261144404c11041d02d84e1308a2202408820e8062ae739],[0xa6ba48f025090430c821041914d35041926057bb77afd7ebf048158b583f3fc65827cb25aa7b747af7826094240cc21041919d09c460944414c2208430847bc1,0x3088110c21016df4ed9cd6a58d6055f56c0ad1cefbc778e741f0298eb1ff7179fbe3e92e85788aee38a989d9881384c2288819844088610803ef67b79a8f041e,0x40fa6b53ee4fd11803b41da8322ef5257e4f3b263f03fb2611b1b004a07ea4fdbf3eec0a7b07ae9815250c6f76782c2f715e24eccbdba44dc943427118251103,0x7b4f07f7ecbf104da5b4ca7fad3fcdf304e2304a08820a809c460942404c2204410847bd9b96742de99edf8cedfa22bab5c2c0d5b994eb70970eb96e373a63f0,0x224528a448a515215d2bd96e4b089d415c5710cb48a46970f3bb738fe7e2384c2284808820c8cea8ab1522bc42ef2dd5767734a840027291ae807e40ed8e9ff4,0x7405b7d360825042e872c31f6e6154d57a2384c1282410820c83559d895b3ecefc6fa478dd3d9b9d11e8a66a698e4dcfb44d8ea9ed02729ea1b9d7e469e67015,0x81477d982bc74b0e96e8d3dba855ee7a507e74271182519013048210c2100535cdd0a3b169fa98b9c9ad65ee70af95ddd32f6e994ee67b8271182404c1208430,0x17e823915ccbc1a72370927e61dd02aaa6584c0a7fe5d31f6f09d88af2c3fe2c1705023088210c191ff16e7677a7dece94c2304809842082a3dece98fc338b9a,0x384e2304a2202609022084200d6b9a81f14b08e01d94067437fc0cc44b3bf3313a91d7e7ec84e1304a2202608820e8048527937d5459021345204268b8ae0b9d,0x4d81b61011d7e5812d12de7f9768bb58dd8dde85ff1852c3c1cb5a32d]], by decide +kernel⟩
private theorem c103 : okE ⟨9,4,false,0⟩ (q46.take 4) := ⟨26, [[0xc8045848a0cbc9147d50374e7efe3f1454ece1384c22848098241082108c1db38143831c7aeed77767d6fb77b6b14dbf333108b709c483921819dc3c901d003,0xdcd3a2cc9f8500b82c0a8482182410861280a0160902308430640c282451a027058150506204430847a3c0cb89146811c1605023108110c2102404e0a0840882,0x8430844402809c2404c2204430740d02384a0a08408860e81a0471182505033108110c25005b89142809c46094130441074016f2455f701f17366414628aaa8,0xbb3fb10bf354ac01809c260942404c210c21008b49142809c460941404c22042101404e1304a0a02621022184a00a1a98b46f8b0160a2d2450a0271141404c22,0x9f17d12711ea0a0160941404c4208430843a616bf404228a8286516fc6e555aee2141aa5105f70468c4500d088a09b89140d6b9d3c7c831a1914584142229af1,0xc42044107404e1a846110220832024821afa827098451101304810747e3f074cfe8f14cfdfe8f11027759d88bdb50082c1a8282188408820e8210868462050f1,0x41d01384c2284809824108210899efc270984509013048210421133f7eb009c261142404c1208410841374f84e2308a120260904208420bddb53804161541410,0x74f50f1633237e4705c360541408821041d1eee745e2faba9645e2f8be13804d2bb19b88e4db183b5c074a673e2e84e1308a2202609020e80986509013048210,0x137438bef8f71f9befd5c0474a1815933f8be29f704c228881182208321ee6736e05c360541408821041d02fba637e391c796dfb78df4b61f077ea7eebb899e6,0x9c461144404c110c1d014c98ddccacdccdcee650f8362c9684e1a8262104218321ec5bde7d69c09516c271184511013044307401dce3e3be9749e9e2bc70bed,0x7802a1114034222820c9337e2b3171fdbfac2190916d02a467d6fd09d6bb80dcdca3726e877c79e7e1382621042182a1ee07f0a902cb48a1388a12022082a05b,0x566ad6365a3e424a68a0c08e1304a0a02621042184a0270942208430544ca1402c0a82831822183a1fc2542228901384a1a0861102218420280504304410540f,0x47d28228a5114280582508c120843074458500b02a2204609022184204809c250504304430740901382a1208619022184202746228380e8c455f7019893744bb,0xab356aee2c014422a94586f3dd04ce48a09a911410029f036e0dc7df760327345560915035d28b177e04bc5140544a28c52680aa445215088a05484c7c8884d1,0xa0755eaf4e0372070948490877c7efe3969b4ecce200cac8b29fff88e1308a12022083236e40a539ae9f102504604782704d89528cf79e4ee987cdd532bfb1b1,0xacc367d64f1fad1e77ecfcd13e42dc27120e48606770e39a65344d8371dfe0f72c1d239fd167b7e743e6d3c443fc64c75d6e0eee3def41705413104105458eae,0x85048a3404e0b02a0a0c40886108f4782961228d02384a1a04621022184204809c14108110419008b09140961228faa06e9cfdf038a2a76735405ece050e0da7,0xa08408860e81a047054240cc420443084056ca4502dd08a05b29157dc07c5ce220a3145d7b5e164e27ce69c2805c260941410c1208430940501284610860a81,0x706027110130843064022d245b69c2809c13108110c190050d4cf80761f2d9b645169228501382c128261104218422d82809c160544404c2204430940d02384a,0xc7e1406c0988410860c874c7cbf404228a8286516fc593af6bd5ddb506a95b2fb8035222826b44504dc48a06b5ce9e3e404d0c8a7c29375278dd9fdb6bf35492,0xfdac0d51374f84e2304a0904208323bef1f6bcd999f84904334da3e040b99fde36677ef78d204ee2a54df68f5a0b04821022082a3e410d08eb5fdf53e1a44b35,0x8fb2a9881c6dedbc08bc11451eaa9dff7900dc48bb782809c460502204410741314c9dee045488ba075df41a93182d25307b706e8d7a7da250f1aa99efcd54ce,0x9cde37bbf79f7ae852a345485871dee467ba5098250d0430441064026b44506fe86071ac117822f5d6440a8affbcdaf8e1433cd08151419eadfd0051edbc0bde,0x3b8854be432c1df0217210f2b5cdc3aa0b398075a84ddc267c381289457ab69fd37bbf79f524e4f65eb319e067b6a7e965a851e064906fd3393cac30e9277ab6,0x2631022183a3b3a8f70af65d3b4fd271576ac3211fa4c21304170942408c2204430747c9d93f205c160944204410640c5691fe04270942404c22084307453cf0,0x640cca63a681cd23f88160902308430543a160eade6a3d48ff98261142404c42044307461dfcceeeb164545b17f9840871faf0058131081104151c2a0b86c128,0xc93cad5ca49fb2d7abd02a466bda1d494d2bb981492d142925a2b8fc470982404c22041902384c1202621042183a2f1f3de1b4f6eedb9db9098450902304430,0xd9158526f7682811c260941410c1208430940501384a11842183205f0a01605414188110c1d0f66f06809c250d023108110c2101402821022082a3d1ee1ff702,0x545145248a0b04a0984410860c8005288a0b02a2202611022183a04809c2505042044307404e0a8481988408860e8756016684573d7dc06624cda7e3546c51b2,0x4134322933c09bd114135122820053b14f0134322949a08b5114157aa29aa48abe2a00a5116fc0578a296b022924553c8901228152132936d92934114aa28229,0xe2e71fde3db5f98470984509013108110c210bc529f8b7d27369c8a845b0c5166e3f71fde3dc901a2ba62935baa577f6ca3628d95d8029445005108aa400a511,0x530aa04fa814201dc0e9f4e193f1b33dff1b33b8ffc1c692f3e6aa3d42384c1202611020c86d42705424108110419087606dac38e6af68baf7235c1ee62efdc7,0x2f7a3a4798bf1125048bb7b6f022f04504de48a09ac917d1e204037a22ede0a027118250502304410844c801a891699e120260502204150e260df41a93182d2,0xc38a678015222822a245120260943410811041d02404c1282811022083a01bfa18928245d608bc115837d57a3c40b4f5abb420545ebbde08b8915c409bc9176f,0x78efd4141a8b8903ea0a4945414ca8b7acc67bbdba022a24504d6c8a09bc91419241a49e67094828abc587414928a82825178ed0506a2a0a0d45c481667a7a42,0x20e806dfa7e9a4bdaa1562f62f99fd62f99fb3b3b179374e666ea3b09c450901308810644584a1208408820a8eb60d498da141408b08368f53c99f0fea828251,0xe7ef675a7ecda3c14260942404c4208430742f11020b457467b9ce2352d5d028873bc56cbe27ef12bb33d3267fabc4e8ee667dc2e597593384e2284809844088,0x3dc584c0988410860a81f0b6d59c5511c260942404410640b62384c2288809822183a011871fb76cfb8408f38a39a5697dea9a59e5f4b87a9b4c808d9830294,0xe9cc3d480e34bc584c2284408820a820c648b16050e0d01757e5a23f61e6ed9f5df7aa9e5e408c914f71f425fd57dcbd2a2d98fc3d06182a5b9cddcddb99ea8d,0xc949a28900b84a0a0262104218420280942208430545584e2302a0a0c608860e8e942532228502388c1286821844088612809c4605043044106456ffb72d4e06,0x423048210c191161382a2204609022183a02811c460941410c110c2101408e2302a1208619022184a0273622cc9af62fb80f8b9ba20025248a04a49143d568f8,0x4b50f81149228329345025228bb381ac9458bbf025a28a7720c04e2202410860c824d09c4608c12041500c04e2308609022183a00a1a98faf3f1f4a0ac2c2709,0xd306050c8d09dea54a3124e0c08609042182a1d30fafd0108a2e315f87a80949228129245aee2e8354a2e5a8035122826b24509c4605023044106401ad7390b1,0x3a7a7d9c270944404821041913388e2308a4202609042184200ae69902c9ad39f20a84611022182a379e71f270a8bda002c03d6dd3cceefdd5e0ad80605cee03,0x3f600b57fb8bffbd3a70d8150d023088210c1d000925144124a2bf280249454fa676ad625d64ce2304a0984408860c807fdc7e9023d8b623cbfece2b94278bbd,0x8425ad6d42a6cd026ed2893da54e09c461142404c106404e2308a2202609020e8b466706df47f14f68261144410c12044107428ab0e03c507827405c252cb12,0x1aae0ea73d4e9dd5df7fe9c5b82c8bedba959ed10c8c8a5336a054d0f4060169f4ee25fd6e0d14c4b9798eed26d6d5e299c24939ae90e05c360d41408c220841,0x40b61384c2288809022083a01b429a774f8b707bfef38af6f8aa63636bbce1384c1288809844088210899c471984521033088110c210056d4c0a551eb4dcf7e7,0xe899c472182511053088210c2108a909c46094440cc21041d07acf780f3b9f060f192bfe17fbf7a6e87a1d373853c91ebc7ef3ccedac24271184511013044107,0x8c3208410747c41308a1182410820c874909845090430c821041d1f10f00dd39d7dc0003402c13c6d89efb6859fd3e592dde715fde45484e2304a1206610820,0x421881da9dc5ddd575815794c53015a333fb1dc2d338659531d63adb1674b6c5bd25d2d75978b5b44a5e204e2304a1202611022084200cee1b00f1d242611424,0x631652f3381a3d309845110230481064046fe2034366998a92a70d8bb0d41605443048210c19182aa645870fca11be2d7b91b2fb42609444088210c19112973e,0xf9be609c461142404c22044108438abad3fbd9b904cb8360169dee512cbf84895df4395fddd1ab963ae599ba6799c0da79f326f1fb9446d49e41962cf7aedfb1,0x2cda09c46114240441064597d979f7773e1fc3fde5082d16cbe760b86a11042082a02001d4e0d74034047df1d3ee923c68a5ec774b6ff7954bc4416b4fd6e7bc,0x3388e6b31e0f31d43cfb4a1f2bc1a05e11267dc9f8f5933cce927493d71f94270982509013088210c211957f89aa8882e1304a12046110221842079bb1ccfb72,0x456dd3c1204611042182a3f7f6ea84310334be2037906fe2d6dd4d39aaf4271182504821041906aa6789555b72694460942404c21041901308809844082a1fbb,0x3535003d5162d88f2ffb38ae50b6ea154f4fb39dccce2388c128c809824108610802b6a77bda1384c22888098440882108eb6684bc5f3d97b9ce7753550b39c,0x67f705599c2493984c1284821824083200a3b9c6dc1f6755db005e12b2f522c3605023088210c191d48b73a67d9d15333e0aa2384c1202610820c8454ccf3384,0x72d68d49a2388c128880982408821080400a6a028aafe3cfbd4fdf4377b5d4d0d8987ddf75e26aa8ebf3d2ebde01e8d316acf22ac5f53557bd473a2c3a9705df,0x4151b0f02153301cb88af6feb9678a3a78a0e29e15c4034197de0f594c78056d4c0a199f78373720d808e9f6b70fc4b79d457b15ec2ed176bd0ba8501e5ff58,0x6815ee997bcd00b36fb6f8f23cfa10ae690f23bbc09ea09c261144404810641eb17bc03c3e7ef1b1dc3c4b60d3d63f15e9eef99440ef1659137380541404c42,0x5d21cdbf6e86da8bc0cd6745f3ddc6b38b0b62c28919160e05b11c260942404410647e607daa39ed04c228882182408820e851561c078a4f25c0de70b1826c3,0x2308a1202408820e809c261142404811041d0150e8d4be7b43c034266c62962e11bcd00072a22fdf325fd17fbc2bcc75df7ae4edab6adada6d3b16316015bf36,0x109c43048210c1506bd33e3cde74f51eb3720369e6c7755dcc7ef070b94a1f34f104e228460902208323e65084e2284609020a809c261142304811041d02d84e],[0x644243ed8188a1182410820a81e014f33f4f97b5915e57bb4001cb88aa15ca15bdc770ba2bcc26fd993b6b695a5ede3c0ad59b0681eccab4b38d35433c54df6d,0x6c444aa8b7e05428c79cc7fa2b9a04d9a01182404c2208430641122a45ebaa7819793204f4d07b4f26c79a7a3d3e23ce33c42c289151719e211c250902304810,0x509023048106411b81f733e482c12828090820832078b94470942304810544b035a69e9a735400a21154102a2a82054566790102a2ac206455840c8ad0829162,0x8042b27eae09502a2a879a7e69ed1e535425d6258f5212a46e119bcc15805734cde70c136304b02e2ab27a683d6dff543cb6f8e08ae3ce33c42c319f19e209c4,0xacbc9f16df6df1e479f4215e906a4fe06acbc47ac5ef00da79e4974a93df25cc53d63f15e9e59994d7a15916fb3555425090230c8105404e1304a2202408820e,0xaab809c4609424048210c1d14e35e580e249bd5f571ed3c22a8f34f4c623c8b44161448a8b07110da781f87daa39f72e8051ecfd0801024de70541754781d332,0x6882c319d6b9ce23703eda68084c128481106208321745cada812e045035528a6f61bd86a8014422a3199ef7880201a10522c4d8ac2fc0a4918f398ff4575c08,0x2621020c8a5e9705c260944404c42044308402f26378cf6e81dec0d397f2ad0fb9a43c033f675e6f386ab26a6ab180f9054888beae3d6df5c8796dfdd715c791,0xa22c773fb4b6f268defc79bfb799515f75ecbfddcb75e204c2202611020a807ab276dc2d32c775b75b7534e22a8bb128270982508c210c190676e4c00b84c120,0xa8747e761f7349740342666820a95116dbad18ee35e87709335d88a5545bddd5bcb797beebd97dbb91020b45880b84c1202621020c8a5da5085e460a95114152,0x4190056acd83403ef32ad1f771b2f6962597fbb933bbaef4cfeeb88e1304a09020a8a5cf596881b4f363baaef70bf78385ca50f9a2497e66962d0116e2f3b690,0x79f4c103a2940170581408c41041917edbe10bc8c24b29cfbdac91cd34054695728560a95116d17457dc21157df022384a11824082a0d51aaf44709825090120,0x270944308821141905dabfb4171142310841141914bc588e3308a3206621022284217bc03c3e6a07cc46ebde0b67dd50c55f9d5d94fdce88af62bd8e7176a37c,0x84808820c816dab0479c3b4767593b95955f608f2dbf096a0117c2495ec499a183b35307b7066f1d709b90a922828131a9f5e034996adb7c59b7db7c791e7d08,0xd498c16929ae96e4acf7e5df37cd9f58f2dbf500c6807f848cd4059a784b560d82876b728de8dfd341b7c170d81408c2104190b971a29dfc5bfbb3fbe2384c12,0xfaf4e6f1ccaf629060170d42308410643420945484108adad89fd6dbc0bde8dd2cb69bd5b7b6f022d245fd6929bc7099edbc09b99164a7d0fbd67fbac4f87fa0,0xb1da2cbfac0c920d8e8a995c48f1378102c11722291d91dd58e7a02a85143152a2a42294528b7ac10a9116d05825108110415001a49141bfa1b7ab5822d245f0,0xd80c6128084e2304a1202611022084221246e16ca8fd7490768a66f0de7021172f6960ea2a4980550a281608b9117d23bab1cf7c08626545bd624a2945484108,0xc06e0b02a1202611042084a1c905a2b920b4543ef482d16fee198904a2eb8257960614c73dd3e5ef79c2692982e1b02a2182410820e8fc909767d63cb6f8f37,0xc12084106450223750274a6def76c742d6adbcfbce0fea8c686457ad116f1a683d401fd71d99e6678180dc360542408821042116f0180dc16090130882104210,0x42182a376c6acf7b8776c5e2b5ab048d431901ef81842f484aec379c2c25c8669a4287114170584304810547081b82c0a88609042083a31e13c7f63f05c1610,0xf356fd6fefb685b09c2611422044106408e2308a1202611022084236e45b16c29b399a40b84a2208609022183a165262c82e0b08609020a8caee316ac1384a11,0x65152dab04c2284811042183200939a2b567bf001273455e2b5ab06d5e326a17379682c0a8282102208323be5db4aecef37547b301b1fd8fea002cfe3e7b6151,0x29ba1f4b2d4df7de3fbc3121a2c7aaf1e2384c1202611020c82371068a62366481dae98eee30481f9f0582410c1204430642c90a0c455905c1610c1204150408,0x10522b420a451e0371181519013088411c2505e9c473186519093148411c2100b638cd058fd37ed8ff8a7103c7f4098d35438ebc2d8b60c790ea01eb6ffb438f,0x6682d26d537df78fef1c2d02f1e1388c1202611020c823708f7a76bcd992de7a1ef0b2b0828445cacccf2581805c3605443108110421187de10322c421a89b12,0x70c409ed266f84b32c49dde3f15b7f71be023c9c09992cc9e5b8db44f580ffccfd749e9345ed7a2f90aee50774e6683ee09b06f381bce9ef5cbeb6ffa6828113,0x740c2709825048210c1916ddf6af3325d0b0741d074c59d74170982510c12084307446feebf096dee4152e0c8b0fed704a8151571ef1b7e3ce69d43095835789,0x7aec6f8b0e5afc530cf3420945484108a2be81f9fede05ef07116acb3f92bb7be6045a88bf9fb6858727bbb78137322931687deb22b340ebbe837f6305a3e60f,0x845da9f9b7e7e0c928e7778f05e48f7f3e4025428a08b891664f327ef1c48af5d0c5468a908a914a2deb233d882c1288608820a800d288a0d490fc95d608b511,0x90270902208430544c3cf9370da93d88a91d7c817d50cdfdeb20582df1f6e48bda59df78ffe025428baa822e245f52911a2f78e7af903131a2deb12914a2a420,0xba2d83fcc1b578f97f64f094170d843088110c19112cbe12c47582a9a3af1aab44255c99bc680b88a1208609022183a21c653c38170582510c1104190aef7e2f,0x508c12084306402a6145e5a72ee1054c28b68fdf2c12e90e120f7a8dd24160942408c1208430743a160ea37ecbfbf1f98260942408c2204430744f77e6a09827,0xbd59caa17abcb00e544501ce88ada16c270984508c12044107408e2308a1202408820e8db916c5b0a7be70e05c2511023088110c1d1115d89aab2bb8c79609c2,0x6f9539ed2e80ed14f96c8965f135510219454be58261142408c12084307471bcb4e5f01aab47ef961021c7027d3796d0e2fe55a92ef5c292c06c7f63fa800b3f,0x67ac7fa1bed8fc2709824048210c191a1ba1be3fa04e12d1e5b109c4609412041502dc2418b61d403d6dff77b43ce86ef6b99d55a1b87e261f03296886d391b8,0xc0a8481184408420380dc160542408c2204211beaefab6a020145b5210522b420a45160171181511013088411c2505e9ca839cc61943424c52104709402d8c3e,0xedd7d55a1b87e261f687b506228691b84a8d35c2ba5bbda0dc360541408c2208410843860e45704188ae18391599edf545815c360544410c4204410940301b82,0x43d93726f381bc4977ae5f5b7fde67a81343799]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
mutual
private theorem c104 : okE ⟨9,4,false,0⟩ (q47.take 4) := ⟨21, [[0xe3fd3842711845090330482104211bde1c36d23cdad96332ad842dab302c0a8862102208320841510c2204410540473934ddafa6dd07b04d8e826c338701ee83,0xab625a720f7abf5705c2509012084306418905054696b2cea373105c1510c2208430647f9420d45494e7583b074b4e903b98984e1308a1202609020e8fc7e8c7,0xf50043794dbde1c270c5d1def2e1f0c100743a48768775303b43d7012f49f39098450902304811041d0ba5a2f653acb02b6a1384a0a06611042183a3049a3dee,0x9d6e1f9b76e067c132f67b4f2c549a41ee8c68c5fa73120a420f0f9bf0feaa3403605443088210c191d4aea92d175f8f01fd49a9028279be9220f32cfc7faad3,0xc6553d87cdf87f857a86fc3fc2bf20431a62308a1204608820c8118451102304811041d13eef88144f988c228481182408820e89f75a2308a2204609022083a2,0x41511bf1bedbe5005c160544308410646387ca00b82c0a88610820c871306b4a70e8fda53eeda5b481dcc3f88461142408c12044107400ffc09c3e07d27e9ed,0xf1091d876840c0386e41d5ca1eb83b526ccf33fe3d5a732c32cb5322c1b81388c1284809042083a1da7d64c6fdefaaaaece150729874ecafacdd9505c3608c21,0xeaa3782e1b04611020a8887535551dfcb6e73afb604e1308a1202608820e80a3367d40984511013088110c1d13398fe6790cace6a3bc6d6c34e2d00dc2694987,0x29c38270942404c2204430744cf9d99e40810ca2adc87ab105c2509023088210c1d0cf1a01e0247e1fc436bb1d3ac538213323a0958fea32d76921d15cc30b22,0x805b18702ade1737dbc26fb984341ea9a548a2e216e120c5b0c813da37f424fbe73424e4dd21cde133f09859b74ce2384c1284809820c82370df2a6127fc1da,0x8a1bbf86ef081914020c02e0a8682188408821082c40c8ad881914adda8080516db7b1a103228f01b84c0a84821844208e1286040c8a2384c32948198a4208e1,0x83a15852f3391bb9d5ee16cb7e670513e76848ec39ae9542158085ea3af8ff68dfd8157d573605525e439bc267e07014f99cf5846e12a34fd497f9c212736406,0x5699c74e1107bc79d58f63fdcfa3ff0f5b61b82c0a84611042083a2cbdceed67cf6e575debbc4ee71c217454ed50371dd077ff20fdb26e0a1388c22866110421,0xec38423ee14bb26790384123b1d380e211d37e204bf102c0a8482182410860e848e5e90170581510c21041904086916dca3842609424088210c1916238771b7b,0x6054caf2b2f61c24dd3afc4e66d17d6c09572f1182509022044106416f82d293a682e1304a22046110221842123e9268fc7673459c21384c1282611042183a12,0x5568c460942408c1204191f101559334248e5e9347e408a516e95204648a7088c228480984410860e825ce108fe056133c81c21ee60db6d105d733951c75ccba,0x2dbd8b85230322d90145f3f54680d07ac1cd381cd11c260942404c210c1d063f61384110c9847f79be9a0381ea8d0655bea9a548d29222345204448a92706121,0x62ceed6ce06efaef79bed1b8e5eaa8dca0c1ea9a548d2de7f9bfb211b819d23e35aecf88811c581a0abc5178d09b14bc27098250901210430740ae8081516cb7,0x3325828669f3a72cd3afa88492205d4270902308430546bbb5dd43f321386c0a04621042183a37c99c11301c564dda9bf7c17c9bd608144c0cab9df7b7dde47f,0xdfaf72cc05630cb7d7484ae83b30c7a72669c37292d1598804e228881186408860e84f55362092d03efa7f9968f2d2bbf05c2508c1208430640c97f7bbb25a2b,0x86509023048110c2102dd380ed39fa79c64f04a02c90a0dac4209c160942408c220843084750270581505023188110c2118ac6d40a999e81ff303849bb64d564,0x283a95fa8380e3b525300b82c1a84621042183a1d02e0b02a120461104218422d09c160542408c2208430847512c2d1d41384c12848118240886108fff982709,0xc15830f37055880158e300d7b90b4b0e53743e57fd906d116fbc5f6e7c606e5b5b2cc3e2d3eaf188dffdc26769819dc3848b646ffdf1cfd9917dc9cc4fefac57,0x8a1204619042183a00a67044f0715884b2c3a7ddee10c38b7c10649bbbd9a3d692ea792e703bed2f54681b93e93de38161339a768e34db4678924f16cf95d60a,0xc190c2bd48824fcc03ef676b6b527ac205c1605023088210c1d15857bd3b9753a9a095669df9819c5cecb29d7d2aa92204581384811842182a3a1e86be56138,0x48a3ea81ba73f5f25a659b3ab0d5767028707ffed376cfacabaccf134a6fcc921c2dc26d20e48606770fde9d57a47507b1ed4cda37291b54b440270582310811,0xe1304a2202609042184a0280942408430540c282451a0270581504c62044308401282450c5848a3408e128481988408861081202704c420441064012c2450458,0xb20a0270581505043088110c2503408e1282621022183a06811c150d023108110c21019b1914137222826c6455f701f17348828c516f30810c228d971e5e1402,0xe040b4522e5dd1ec1dc6ecfed95f9aaff5030138282184218320096922822e2450a027050420443064014353cbf867cbd5b125a48a1404e0b04a0a0441086108,0xb4f1638f643821a11a16961ca2ff74aaf1c0501b0282104218321d365efd0108a2a0a1545bf204308b79850b215eaec97dc01aa1140b5c22816e245035ae6c5f,0x879288ac380cee1cffe7d2157933e16756168dfab0b4567582b066e9f7bb2aec33882c0a84821822083212950920860199df26ab68fa4bda2b3e92e049ddd0f0,0x170582410c110419041871142b791c258d16e13099d64eb167e28753770a4286cfe9bc83561ffcce4bbe4b47d7c968acecef93c0ee2af3d5d8671c7b01a70b96,0x66c04a25170e02140a2db4ee8f3a3c02a6114e10365e61388811824082a257de9c0a439fa0152f664b0e59a67c479f25a3b3ab0b4567675606aa7deece13e2c4,0x4308af08151715b27fd082e1b08809042183212102a29aa0201451d33c1711444048210c191eba3c02a6114e10363072bb471c46fe6404448b915c8ab01f365,0x60a81b22a19f0902384c228481984408861280a0271142404c11041d19150cf82809c26114130441074020c931900b7922e2378a022245404448ac0861158312,0x4e1308a1206611022084a02709845090330881104211686454281142404c110419008324fc3fa5dc161870130481984410860c8484468bbcefd602c12044088,0xbce2304a0984408820c816c27118250901304410740a7fef67bd9093d60147130384e77d80aeff2565271c14c0150a8a12a1517a5dc1dcade7cab406b4322a14,0x1be2c375ef7d6483d943579a077abcf59a67de753c5bb6c42dd63ec52520414fc5bc55c41609043048105453421a11f780eb4d0ff95817ef890260118b1f9ad8,0xb738a4e5ad8d4cf6e03f6a381f8b7f37ca2c1709423088110c191d6e2dce4bfdc6ae57efac334f981b6a3b0397e6462462b13dd1bdb62b6de70a9123345dd775,0x992ccccc261a009ff5f2f29d7d7ce491022c09c2408c210c151e836b9c1388a1204621022183a22e67044f06e9400c7deea2aabb12cbe27cb554a7e2de3f339d,0x109c46114240cc1208410846f7870db48f36b658ccab610dc9d9816054431081104190420b02a2184408820c80b5d269bb5f4dba16be9bf413559c380e0c1805,0xfbd5fab82e1304a1202410860e83120a288d2d659d46e620b82a2184410860c8ff2841a8a929ce9ea7c1d2d3a40ef5261384c2284809824083a3f1fa31f8ff4e,0xbc384e18ba3b37c970f84cd03a1d243b43bab5fa1eb809984f9c84c228481182408820e85d2d17b29d65815b509c26094140cc220843084609347bd893cb4e4b,0x9f04cbd9ed3cb152690657463462fd3989051e0787cdf87f553aa0d81510c220843064752baa4b45d7e3c07f526a40793e6fa4883ccb15a7f55a7ea0086f29b7,0x3fc2bd4b70ff0afc810d2988c228481182208320461144408c1204410744fbbe20504e62308a1204609022083a27dd688c228881182408820e8a75b87e6ddb81,0xdbe5005c360544308410646387ca00b82c0a88610820c871141a53875534a7ddb4b69035f87f108c228481182408820e801ff81387c0fa4fd3db8fde9ec3e6fc,0xbd5386e41d5ca1eb83b526ccf33fe3d5a732c32cb5322c1b81388c1284809042083a1da7d64c6fdefaaaaece150738874ecafacdd9505c3608c21041511bf1be,0xaf0b437dbc209c26090130843064686e869a0f556cce70da68f0b62d81e343204f68dfdded6f9a1bbdafdf55686eaa4987c0ceaa4800931161220d2cc237f103,0xe0b02a1204611021080e037058150902308810846fabbea8d44d96f63420645160171181505043088411c250c081914a839cc6194940cc521047094019de3e67,0x99ef0fea686eaa4987da1ed549270607e11f0cd8febf163bda0dc360541408c2208410843860e451b970c1c8af0819177d5160570d8151104310811042500c06,0xb84a2204611022183a1244126aacaee2d3842709413088210c190579ce10437095e799f81c212e90e9c0f7a8e1d0f64dc842b010a60657c7fb46fef33deab437,0x810e3441b4217b43d719bd490eb33fbe037857844086f7b08e0848047387a33e4564a2d84e1308a0984408820e811c461142404c11041d1b722d8b614f7ce9a0,0x54ce1384e1f7b2fb9f81b738b0af508b9deee4995fb8fa1c3503e2a6d381f029f2d891cbd26aa204328b967084c228480984410860e825ce1043c0ac267e0708,0x964be529f8509c461142404c4204430845bba9799fea773bdd1802e670504e7ea80a03af96b4ff2eb695c270942408c4204430745bbbddc90cf7395e62f48055,0xd004a8b76882f493a682e1304a22046110221842123e9268fc7673459c21384c1282611042183a12ec38423ee14bb26790384122f1d380cb91dac7980122634f,0xce108fe056133c81c21ee00db6d105d24b2a38eb9924195fef80d1bd1bcf2fb47c8c411ec48c4709c3bde2022d84e2308a0984408820e811c461142404c11041,0x3308fef37d340703d51a0cab7d534a91a5244468b9bf38303f0835462304a1204609020c8f880aa099a12472f49a3f204528a5847088c228480984410860e825,0x2047160682af145e3426c52f09c2609424048410c1d18a020545b2dcb6f636aa89181916c80a6b9faa3406832f9a7039a2384c1284809842183a0c7ec2708221,0x5401f7d39f726efb56cf46ddf3167f53608144c0db19df7b7dde47f62ceed6cef40bfaef79bed1b8e5eaa8dca16faa695234b79fe6fec846e07288f8d6bb3e2,0x3e69d0ada3cb60339bddf13d496ea05e7b4270d81408c620843074750160542310810540508e6663ac7f5a73af5a77a4bab452443f313d493a8902708c420443,0x1184410820e8cebdacf7c3effb59dacd546f0347a6e98e3a0686cf9cceb17484ae96ba6054cae9d7bcae9c2c2f7b4523ea85407e9199204e0a84621022183202,0x62308a1204608820c8b45f587d2397f23c92bbfc7e54cb1d2b4fa30e8e126e9b606d3cc471182509012044107425b0fa415c170d81508c22084107402e1b02a,0xc271184509013048107401b4b3b5740b31ff3eeb687984950e0529ce1cba0e3da6e87ff780c77483ccb007f880ffa907f2b2e93de7cdf37b900f65692e1f0997,0x28df7cd7d20b02a1188410860c8ed65b87cc103a280fd9ca40510e75787c3605423088105424885a3d405c360542308821041d06fed600887c82de5bc3849799],[0x11fdbb3d0fbe1bf67386d16e6709c261142404c11041d008bf0ffe7dc10370dd35f8c8ed38c968897a401fec9fa96cba0b82c0a84621022183a05b029ae66fdf,0x2dae3aaaae0ee9cc21584fbda1e87ae31d25ffd416c48135551bb4beef9be34bcd058150501308841041d01eab79b48f84849543aefff2b8b97f0aa4a6ead687,0x35a5c6f783ff10322c3e1cd81579be92f7e7bec2e4385775fa00ce5204f69316e1517d23eac336a1fe16f004ced107377371c24bcce03f07fe676ee7f8dffeeb,0x220c450846dcff84e2310a2208611062284236e40a909ae9f165707fc461384c1282610860c836ee0fd7373a160e83a0eaf15f0f05c2609413108210c1d16f18,0x6cc3a6db774cdef4eae02e1b0aa1a046210822842074170d8150d02310841142103e09c160504308821141d021fa82384c2284811884088a10809c461944410c,0x67b440da59daaf02baffdcfedcabaaef2a0529cc723dede41a02faac260941404c2210410747831a15f87ac321384c2204609022083a2d1a702eae31cdf3fd25,0x1304a0988408860e816c0a6b9c80e5f19c72d7d21304a0988410860c8dd7b134a4084d16c32ce52028873ab694de9221c71176f24375c04e6e20d85ec2ce125e,0x6b5cf22a2d8b7fadfdf8b0f55867a2e5f8edf17ac9f0f4888d9d55904c247b9f84c2284608820a8cae0fc8cdddd35fb040526a2b078e04bd258645e2ec47c82e,0x1983faf62e8b53fcdf304e2304a120460902208420271182408c1204410746bd9af62c825d637406563a1f63b9787aba3d9961948ba4fabb7cf793eacfab42a0,0x8810645f880d8b6f482d8281b3e6bf28b1efcca5777e8f2edbf6f5d2c491640e1599657817bffabc1abdc0402a426ef9aecddeaf087fde0576eade733d99176,0x17cf6588270982504c4204430746de1304a09884082a1ab015433d6396ce3e6adcf66f21388c1282621042183a1ab73d9684e2304a0988408860e809c2611413,0x13f7cb3f93f2305baafbfbcb4774af6209c2619413108210c1d1]], by decide +kernel⟩
private theorem c105 : okE ⟨9,4,false,0⟩ q48 := ⟨20, [[0x2e0b06a11844083203a9c184e1308a09020a8b44470984509013048107420ab4f2b84dd4f3bdf94d0c3fc2249bbb87f0ff78937939fe4cffc406bbcf9c81a023,0x384c22824082a127c49ea4f504c22848090421832067bb19bfff7c16d3d5950209c46114240481064397b978fbbc15b6b6eaca10722b97be8170d42308810540,0x533bbbe7bc48ba6dcedc88c328881182408860e819dfc60581a1a35d32496c9750dfffd4efc3e0b82c1a84611020c8b670ac95af8782609043088110c1905be1,0xc8a69a1916d090220443044592c209450d83505043088210c1d18cf08fe33e2eb688f7808324e77372e3f02a8a607d6d82e0b06a11842083237326959a545f8f,0x208410847e3c1805844048210c19164f42fd90500b04410860a8ef0c5048b19f65614d8c8a29a1914280583410c22044307401b7639b936ecefa3cde9da534d0,0x61104218423ae9e286459c54360902204430540c69a191433e1203605043088110c1d021a5114534322867c09a51140f3b98d243457a9db8dc060260944404c1,0xb0461102208320d343228500b86c0a0861102208420280dc360504308811042100b86c1184408820c814d0c8a15381e773424d28bd2ee1bc58cf06e1b06a0a08,0xb61c2d84e2308a1202408820e849f17c49ea16c3b299ebd8ee27c5f49df579d5a711c460901304821041d1d2ee0ea2a4f14322a2a4170d8230881104190302e1,0xfab0985cf88e1304a0984208322ae3d5882e0a8482182208323bee10858759c739cbdfff39b7e5fe228481184408820c8b45f43e2ff7f09f304a1184408860a8,0x408860e8ef0c5088a2404e0a84821022183a346c00787bc00d088a08144cde6ddb976737c2a4dbad02a3a6058b4f713384e2282610820a826e36ebf5606dc2fd,0xe80a01410c12044106403850128282182408820e85f701c593484bccf33a021845bc7424b28a0c08e1308819844108610809c25090210c151328500b06a2184,0xaa5516cb3bfdc08a91147bc02a366fc8482d15f89e08282450a0160941408c210c1d1641402c128283186408861081202708c22044306409013868318240886,0x52a8a0b82c0a08609042083a212cca08a151784c3fde18a11154401e1ef02351228204139fdc24f3f38fc27098240cc2208410742b048a82af145b2bf025e28a,0x84e0b02a2102208321f5571eae35b152144a8bc6a77388851aa28c8dce3417e418eee370ee0ee1b6e3de9ffce9f33cce327404308ab72e285515bb5c8791c105,0xfe609c2509023088110c1d0daf99ddd6d95c5b17f982a291bedec9c5fd93a4880be91d3b4facf3f854ab099c0cfd9e09ff11c1609013108110c1d084ae67e84a,0x210c1d0a1e58d06db5eb46bf960a8a47f9968d0aa0aac5e23fdc781cdfd41b7847168fe21061e4520c1c8a0bec0fa90eff8481c343e73ee9dd576e92510163cf,0x90130c8210c21168d0ada21384c1286410820c87d55f81b5b15d41b53b9c5a3f88dcb417d81b403296ffc6ef4137fba788aec44944059f979609c2509023048,0x65ecf8807f3381b4f363baaef4b12479fbe3f99f99236be6e12db2b8b62304a1204609022083a23ba150e8c4609012084105420fe73f101a133fbca1c4709845,0xe7fbb8b5c23e3f000c949171175b5d2c985faf90470941308810542b0561e88e1304a12026083200ad59f4bb883c5f541f75ae5fc22472ff412b3bbc3fa67d83,0x4d3f511b446d83e0b06f0891835ab05098450902208430644588e1308a0a066310221842322ad580a689c56d02e864191da97b5d402a10761de609d777b9fdc0,0x8811041d1facdabdff7cc4f87fbc2389835d22361e9c17d81a6da586f7478ac2a5fac4afc247504c120860902218321857e60984509043048110c1d02dac823,0x446d83e0b06f0891835ab05098450902208430644588e1308a0a066310221842322ad580a749c560132ae864191da97b5d402a1460db0c0fc5b23711c2611413,0x22083a3f593efef989f0ff78471306ba446c3d382fc83b4bc6f7478ac2a5fac4afc247504c1208609022183222fe60984509043048110c1d02dac8207d3f511b,0xfb9ba04e130481182218322c96104a284e0b06a12026210421842319e11f842c2452ac55b2e04a0914106499d5f4ee40aa2981633381f8b646e2384c22826110,0xc02e1b08809842183a2c8d4cbec82809c2308430544768317222842c24542542811c2204410540faa1404e0988408860c8036ec7eb17ebc08b9115bd3b8bfeef,0x42084308467b801e09c2609023084306404e0b04811822183206ffb833e120270582404c4204430840969a451f5433e02d248a079dcf670155b8dc614328a040,0x10820e8e37c0f4bb83b5da007abb5b946dcbff70500b0480988408820e80a0170582404c4204410846e51f55e1e03cee68299517a5dc378b19e05c160d42404c,0xc4204430845bb8c55b7704e1304a2102208321f557727af6c54a502a2d7a77389993eadcaf05f607a05d074320c9edeebda4071de466cbc486784e2302811824,0xde202cc2bf304e1308a120461102218421b5f36e3edb2b8b680fcc150e8df6c84b2a48866fba3b9d6c2a1384c2282611020c85613381a13320ff11c261142404,0xc94db197dbdf35a22dc24b809b19176f133c19a1914035122d33d99f06286454cfbd06fec60b47cfe7049f77028b830499c6421384c1202611042183a1d576e9,0x69ede2b78a33ec522a99f062854548458a0d1699e1201505023088106449c5153ee41a921e5f5da299f0b02e0e28745778beaf5defb1543143228b7b7817bc1e,0xa0d490fffa81279c856d715d051412288427fda7f4160543408c220841074467de9b86eecbd626fbc316322c9c01a19145b064946917459b938a28245dc2210f,0x8aebd764a6cae9ce814079f4b97a4fc892bbf54ce6b5c9dd249f79e2ec385ab6f3feb036853d4de0e27d569e6f3fb4f379edd9e9e4c2e7313764c615b605678a,0x8cbec55d005bdbc06f20f6431554f015a88bb7be6ce8b7099383a79eeede9a84c44cf612b99f681d77d0488c6065bcc1ee519e17e6d9eedada9148cf7272041a,0x65fb53c9c7dc5b03d346929a62a8f3da7dc221053c40d003a748af5d63b1210628545c25519e938a2a7dc821743015a88baf3bd745849c1d3dafb520b45867b2,0xad784e128481184218323a1afdc62a4d7d476bc2fb61dfa97defe0a62f7c0e926285514c50aa28e0db537da71084fa9fea620345d003a7f770a520345bd65dd8,0xf72d09c4508c4204430646c8facb764752bd7b784e2302611020a87c9c4e12a84f550921388c12848098840886108b774a7f6ee09c260944204410641b272630,0xb353e88fd8209423379c45414079e482709013088210c190e8583a777d60b276ff98271184509023088110c2102eef98133122c1d8bb85b9eefcc1b5d8e264c,0x99ed109c260944404811041d00da14c24f39f564c2c75b598793743b6a9b496ea525a2c969b23eb0170942410c12041913ac0646e66dd5277bb6bf3d615d92d8,0x4408c12044108403509381f4096cd1837834d92da6da57c7c0b2d22c0fc232b9e8aa0a5f4ddc0bd56c6aa162eab71b9be50b77cdf233dacdae964c2fd59ac0e1,0xa48dfb68de8df7cdf3b59b561e6c74fe03866701f84e2304a2202408820e805dfe61277591d3f372e41ba1ef09b5a1d21bda14121bf2634d90d921dd09c26094,0xe25fd10ee84e1304a22046090220842010ac9c0fa04b62042a8a408551787afec96d36c2f00a4848b7ea23708cde7a2a815cd3fccc08c2b5042b015814bc0b37,0x740d5a8215820a22978162fa48dfb68de8df7cdf3d09b561e6c74fe03866701f84e2304a2202408820e80369e61277591d3f372c1ba1ef09b5a1d20bed0a090d,0x6433cd08151419eb1574016f6f02f783d915089012281c6def98097c228b7091b729eeede0a0271182404c2204410841314c9deeccfb40ebbe837f6305a3e60f,0x2f58988151419eda9e4e3ee2d8324a349d0027baec5cbb844216d3881dfb92457ae852a345485e3fef7233d271454fb906a486071ac097c22f5d16036e56beeb,0x170582510811041906c951f021384a1204610860c8dc2f03b8c54d768cb077c085f543ca8eee35c12732bcaabbb58f4017288427eda7f53101a2f7ee5eee127b,0x860e81777cceee83b1770b62ff306d5e3898e56e1505c3609423108110c1d1b23eb38576474ed3f494f7c9c4e12ae4c2104905c2509013108110c1d1f2764fc8,0x85d0d0ba01d172fd9364ea6aa37ec8150fd0e1204611042182a125eb1810c40f9cae806f20fddd602c120261104218321d0b0756f1f58a3f304c228481184408,0xd388e130480904208320cb2d1b44201a9849164db1beddf1ef676d79936ee27c69f67493da22388c128c809824108610802b6a6e7621384c2288811824088210,0x8297d3f1d6f9cbcb21db73cb62a63bb96e5b649e2b47c0b178fcd43092d0a1e840cf3c36c3ed115d46e6953eea5b06c0a0461104218323a96db25a3b39965a2e,0xfab0ef1577384c128482184408860e877b0810722c406f647eb55880517ced092126243b250e5d0888e1308a120860902218421dec9e2b47ea7d9367d18a7968,0x5f6f6deb445b849704809c1408c2204410746de2678334322806a245a67b33e0c50c8a99f7a0d498c16929e497be127ddc0a2e8c126a1c3a1369f70b5eeff874,0xade28cfbd133e0c50a8a908b141a2d33c2402a0a04611020c8938a2a7dc837f43cbebb4533e3788b838a1d15de2fabd77bec550c50c8a2dede05ef47b25369e6,0xc615b605678aa0dfd0fffa81279c856d715d051412288427fda7f6de28cfbd370ddd97ac4df7862c6459380343228b60c920d22e8b3727145048bb867fda7b78,0x48a467b939020d4575ebb2536574e740a09cfa5cbd2327e92bbf54ce6b5c9dd249f79e2ec385ab6f3feb033b53d4de0e27d56c6f3fb4f379c6a9e4c2e7313764,0x20b45867b28cbec55d005bdbc06f28f64315779c056a22ededbd9d16e1327074e01b89176f4d4262267b095ccfb40ebbe821763032ea60f6c8cf0bf36cf76d6d,0x901a2deb2eec32fda9e4e3ee2d81e983494d315479ed3ee19f53c40d003a7f7aeb1d89083142a2e12a8cf49c5153ee41222180ad445d79deba6f149c1d3dafb5,0x4a2102208320d93931856bc270942408c210c191d0d7ee31526bea3b5e17270ee05ef7f4c5ef81d24c50aa298a15451c1b6a6fb4e2109f53fd4de801d3fbb852,0xc2dcf77e61024c713267b9684e228462102218323647d65bb23a95ebdbc271181308810543e4e2708fa27aa84909c460942404c4204430845bba53fb7704e130,0xa4ef76d7e7ac2bb25b0166a76711fb04128493f388a828273c904e120261104218321d0b074eefac164edff304e2308a1204611022184232bfcc09989160ec5d,0x6ba5930bf566b038667b442709825110120441074033b53093ce7d5930b1d6d661e4dd0edaa6d20edb06a4b4592d3647d602e1284821824083227580c8f4cdba,0x4877427098251102304811042100df64e07d025b3460de0d364b69b695cdbb80165a4581f849273d15414829bb817aad8d542c5d56e3737e37db5df37c8cf6b3,0xa085602b06b02cde9237eda37a37df37ced64db9b1d3f80e199c07e1388c1288809022083a017439849dd6474fcdcb906e87bc2b687486f6850486fc98d36436,0xb687482fb4282437897f443ba1384c1288811824088210804852703e812d8810aa29021545e1ebfb25b4db0a6dc1490916fd446e124fcf45502aaa7f99811856],[0x81d77d06a4c60b494c1edc1ab5042b04144d6058be9237eda37a37df37cf424db9b1d3f80e199c07e1388c1288809022083a00d6b9849dd6474fcdcb06e87bc2,0x4be117ae9bc436e56beeb6433cd08151419eb1574016f6f02f7a3d9153801c6dedbc04be1145b848db9006e245dbc1404e23048098440882108262993bdd99f6,0x84fdb4fea6fbf72f77093d97ac4c40a8a0cf6d4f271f716c19241a4e8013dd762e5dc33f6d3881dfb97bd742951a2a42f1ff7b919e938a2a7dc837f43038d60,0x70942404c4204430747c9d93f205c160944204410641b2547c084e12848118421832370bc0ee31535da32c1df0217210f2b5cdc3aa824e657955776b1e802e51,0x756f1f58a3f304c228481184408860e8caff33bba0ec5dc2d8bfcc20438e26395b854170d82508c4204430746c8face15d91d3b4fd253df2713847e930841241,0xb9d884e1308a22046090220842174342e80745cbf64d93556aa37ec8150fde10481184410860a843feb1810c48f9cae806f28fddd602c120261104218321d0b0,0x1d9ccb2d111c260942404821041d02384c1202410820c832cb46d107f7a61245936c6fb77c7bd9db5e64dbb89f99d9d24f6888e2304a3202609042184200a9e9,0x7968829053f1d6c830f22bcb21db73cb62a63bb96e5b649e2b47c0b178fa043092d0a1e840d53c36c4c24a22ba8dcd2a7daaad83605023088210c191d4b6d92d,0xff874fab0ef1577384c128482184408860e877b0810722c406f647eb5588051dced092126243b250e5d0888e1308a120860902218421dec9e2b47ea7d93dd18a,0x43a1369f70b5ee]], by decide +kernel⟩
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
mutual
private lemma r_9_0_0_0 {G : Type} [AddCommGroup G] {a : Nat → G} (hcfg : ValidCfg ⟨9,0,false,0⟩ a) : False := let hrun := @runOuter_sound_ex G _ ⟨9,0,false,0⟩ a hcfg (by decide) (by decide) globalHTree; let hbr := branch_step_sound hcfg (by decide) (by decide); let hbr1 := stackRefuted_branch_singleton hcfg (by decide) (by decide); let sp := @stackRefuted_split G _ a 9; false_of_stackRefuted_init hcfg (hbr 0 (initEqs ⟨9,0,false,0⟩) (sp 1 q0 (hrun c51) (sp 1 q1 (hrun c52) (sp 2 q2 (hrun c53) (sp 1 q3 (hrun c54) (hrun c55))))))
private lemma r_9_0_0_1 {G : Type} [AddCommGroup G] {a : Nat → G} (hcfg : ValidCfg ⟨9,0,false,1⟩ a) : False := let hrun := @runOuter_sound_ex G _ ⟨9,0,false,1⟩ a hcfg (by decide) (by decide) globalHTree; let hbr := branch_step_sound hcfg (by decide) (by decide); let hbr1 := stackRefuted_branch_singleton hcfg (by decide) (by decide); let sp := @stackRefuted_split G _ a 9; false_of_stackRefuted_init hcfg (hbr 80640 (initEqs ⟨9,0,false,1⟩) (sp 2 q5 (hrun c56) (sp 2 q6 (hrun c57) (hrun c58))))
private lemma r_9_0_0_2 {G : Type} [AddCommGroup G] {a : Nat → G} (hcfg : ValidCfg ⟨9,0,false,2⟩ a) : False := let hrun := @runOuter_sound_ex G _ ⟨9,0,false,2⟩ a hcfg (by decide) (by decide) globalHTree; let hbr := branch_step_sound hcfg (by decide) (by decide); let hbr1 := stackRefuted_branch_singleton hcfg (by decide) (by decide); let sp := @stackRefuted_split G _ a 9; false_of_stackRefuted_init hcfg (hbr 90720 (initEqs ⟨9,0,false,2⟩) (sp 2 q8 (hrun c59) (sp 2 q9 (hrun c60) (hrun c61))))
private lemma r_9_0_0_3 {G : Type} [AddCommGroup G] {a : Nat → G} (hcfg : ValidCfg ⟨9,0,false,3⟩ a) : False := let hrun := @runOuter_sound_ex G _ ⟨9,0,false,3⟩ a hcfg (by decide) (by decide) globalHTree; let hbr := branch_step_sound hcfg (by decide) (by decide); let hbr1 := stackRefuted_branch_singleton hcfg (by decide) (by decide); let sp := @stackRefuted_split G _ a 9; false_of_stackRefuted_init hcfg (hbr 92160 (initEqs ⟨9,0,false,3⟩) (sp 1 q11 (hrun c62) (sp 1 q12 (hrun c63) (sp 1 q13 (hrun c64) (sp 1 q14 (hrun c65) (hrun c66))))))
private lemma r_9_1_0_0 {G : Type} [AddCommGroup G] {a : Nat → G} (hcfg : ValidCfg ⟨9,1,false,0⟩ a) : False := let hrun := @runOuter_sound_ex G _ ⟨9,1,false,0⟩ a hcfg (by decide) (by decide) globalHTree; let hbr := branch_step_sound hcfg (by decide) (by decide); let hbr1 := stackRefuted_branch_singleton hcfg (by decide) (by decide); let sp := @stackRefuted_split G _ a 9; false_of_stackRefuted_init hcfg (hbr 81360 (initEqs ⟨9,1,false,0⟩) (sp 1 q16 (hrun c71) (sp 1 q17 (hrun c72) (sp 1 q18 (hrun c73) (sp 1 q19 (hrun c74) (sp 2 q20 (hrun c75) (sp 2 q21 (hrun c76) (sp 1 q22 (hrun c77) (hrun c78)))))))))
private lemma r_9_2_0_0 {G : Type} [AddCommGroup G] {a : Nat → G} (hcfg : ValidCfg ⟨9,2,false,0⟩ a) : False := let hrun := @runOuter_sound_ex G _ ⟨9,2,false,0⟩ a hcfg (by decide) (by decide) globalHTree; let hbr := branch_step_sound hcfg (by decide) (by decide); let hbr1 := stackRefuted_branch_singleton hcfg (by decide) (by decide); let sp := @stackRefuted_split G _ a 9; false_of_stackRefuted_init hcfg (hbr 162024 (initEqs ⟨9,2,false,0⟩) (sp 1 q24 (hrun c80) (sp 1 q25 (hrun c81) (sp 2 q26 (hrun c82) (sp 1 q27 (hrun c83) (sp 1 q28 (hrun c84) (sp 2 q29 (hrun c85) (sp 2 q30 (hrun c86) (sp 1 q31 (hrun c87) (sp 1 q32 (hrun c88) (sp 1 q33 (hrun c89) (sp 1 q34 (hrun c90) (hbr1 5661 q35 l93_38 (sp 17 q36 (hrun c91) (hrun c92)))))))))))))))
private lemma r_9_3_0_0 {G : Type} [AddCommGroup G] {a : Nat → G} (hcfg : ValidCfg ⟨9,3,false,0⟩ a) : False := let hrun := @runOuter_sound_ex G _ ⟨9,3,false,0⟩ a hcfg (by decide) (by decide) globalHTree; let hbr := branch_step_sound hcfg (by decide) (by decide); let hbr1 := stackRefuted_branch_singleton hcfg (by decide) (by decide); let sp := @stackRefuted_split G _ a 9; false_of_stackRefuted_init hcfg (hbr 242666 (initEqs ⟨9,3,false,0⟩) (sp 2 q38 (hrun c94) (sp 2 q39 (hrun c95) (sp 3 q40 (hrun c96) (sp 2 q41 (hrun c97) (sp 2 q42 (hrun c98) (sp 2 q43 (hrun c99) (hrun c100))))))))
private lemma r_9_4_0_0 {G : Type} [AddCommGroup G] {a : Nat → G} (hcfg : ValidCfg ⟨9,4,false,0⟩ a) : False := let hrun := @runOuter_sound_ex G _ ⟨9,4,false,0⟩ a hcfg (by decide) (by decide) globalHTree; let hbr := branch_step_sound hcfg (by decide) (by decide); let hbr1 := stackRefuted_branch_singleton hcfg (by decide) (by decide); let sp := @stackRefuted_split G _ a 9; false_of_stackRefuted_init hcfg (hbr 5167 (initEqs ⟨9,4,false,0⟩) (sp 4 q45 (hrun c102) (sp 4 q46 (hrun c103) (sp 4 q47 (hrun c104) (hrun c105)))))
end
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem cert_refute {G : Type} [AddCommGroup G] (cfg : CertCfg) (a : Nat → G)
    (hcfg : ValidCfg cfg a) (hk4 : 4 ≤ cfg.k) (hk9 : cfg.k ≤ 9) (hm : 2 * cfg.m ≤ cfg.k)
    (hpos : if cfg.m = 0 then cfg.pos ≤ (cfg.k - 2) / 2 else cfg.pos = 0)
    (hzs0 : ¬(cfg.m ≠ 0 ∧ cfg.k = 2 * cfg.m ∧ cfg.zs = false))
    (hzs1 : ¬(cfg.m ≠ 0 ∧ cfg.k = 2 * cfg.m + 1 ∧ cfg.zs = true)) : False := by
  have hrun := @runOuter_sound_ex G _ cfg a hcfg (by omega) (by omega) globalHTree
  rcases cfg with ⟨k, m, zs, pos⟩
  dsimp only at hk4 hk9 hm hpos hzs0 hzs1 hrun
  match k with
  | 4 =>
    match m with
    | 0 =>
      simp only [↓reduceIte] at hpos
      match zs with
      | true =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c2)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c3)
        | _ + 2 => omega
      | false =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c0)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c1)
        | _ + 2 => omega
    | 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c5)
      | false => exact false_of_stackRefuted_init hcfg (hrun c4)
    | 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c6)
      | false => exact hzs0 ⟨by omega, rfl, rfl⟩
    | _ + 3 => omega
  | 5 =>
    match m with
    | 0 =>
      simp only [↓reduceIte] at hpos
      match zs with
      | true =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c9)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c10)
        | _ + 2 => omega
      | false =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c7)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c8)
        | _ + 2 => omega
    | 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c12)
      | false => exact false_of_stackRefuted_init hcfg (hrun c11)
    | 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact hzs1 ⟨by omega, rfl, rfl⟩
      | false => exact false_of_stackRefuted_init hcfg (hrun c13)
    | _ + 3 => omega
  | 6 =>
    match m with
    | 0 =>
      simp only [↓reduceIte] at hpos
      match zs with
      | true =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c17)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c18)
        | 2 => exact false_of_stackRefuted_init hcfg (hrun c19)
        | _ + 3 => omega
      | false =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c14)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c15)
        | 2 => exact false_of_stackRefuted_init hcfg (hrun c16)
        | _ + 3 => omega
    | 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c21)
      | false => exact false_of_stackRefuted_init hcfg (hrun c20)
    | 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c23)
      | false => exact false_of_stackRefuted_init hcfg (hrun c22)
    | 3 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c24)
      | false => exact hzs0 ⟨by omega, rfl, rfl⟩
    | _ + 4 => omega
  | 7 =>
    match m with
    | 0 =>
      simp only [↓reduceIte] at hpos
      match zs with
      | true =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c28)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c29)
        | 2 => exact false_of_stackRefuted_init hcfg (hrun c30)
        | _ + 3 => omega
      | false =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c25)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c26)
        | 2 => exact false_of_stackRefuted_init hcfg (hrun c27)
        | _ + 3 => omega
    | 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c32)
      | false => exact false_of_stackRefuted_init hcfg (hrun c31)
    | 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c34)
      | false => exact false_of_stackRefuted_init hcfg (hrun c33)
    | 3 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact hzs1 ⟨by omega, rfl, rfl⟩
      | false => exact false_of_stackRefuted_init hcfg (hrun c35)
    | _ + 4 => omega
  | 8 =>
    match m with
    | 0 =>
      simp only [↓reduceIte] at hpos
      match zs with
      | true =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c40)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c41)
        | 2 => exact false_of_stackRefuted_init hcfg (hrun c42)
        | 3 => exact false_of_stackRefuted_init hcfg (hrun c43)
        | _ + 4 => omega
      | false =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c36)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c37)
        | 2 => exact false_of_stackRefuted_init hcfg (hrun c38)
        | 3 => exact false_of_stackRefuted_init hcfg (hrun c39)
        | _ + 4 => omega
    | 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c45)
      | false => exact false_of_stackRefuted_init hcfg (hrun c44)
    | 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c47)
      | false => exact false_of_stackRefuted_init hcfg (hrun c46)
    | 3 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c49)
      | false => exact false_of_stackRefuted_init hcfg (hrun c48)
    | 4 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c50)
      | false => exact hzs0 ⟨by omega, rfl, rfl⟩
    | _ + 5 => omega
  | 9 =>
    match m with
    | 0 =>
      simp only [↓reduceIte] at hpos
      match zs with
      | true =>
        match pos with
        | 0 => exact false_of_stackRefuted_init hcfg (hrun c67)
        | 1 => exact false_of_stackRefuted_init hcfg (hrun c68)
        | 2 => exact false_of_stackRefuted_init hcfg (hrun c69)
        | 3 => exact false_of_stackRefuted_init hcfg (hrun c70)
        | _ + 4 => omega
      | false =>
        match pos with
        | 0 => exact r_9_0_0_0 hcfg
        | 1 => exact r_9_0_0_1 hcfg
        | 2 => exact r_9_0_0_2 hcfg
        | 3 => exact r_9_0_0_3 hcfg
        | _ + 4 => omega
    | 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c79)
      | false => exact r_9_1_0_0 hcfg
    | 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c93)
      | false => exact r_9_2_0_0 hcfg
    | 3 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact false_of_stackRefuted_init hcfg (hrun c101)
      | false => exact r_9_3_0_0 hcfg
    | 4 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpos; subst hpos
      match zs with
      | true => exact hzs1 ⟨by omega, rfl, rfl⟩
      | false => exact r_9_4_0_0 hcfg
    | _ + 5 => omega
  | 0 | 1 | 2 | 3 | _ + 10 => omega
end Certs

lemma sequenceable_le_nine {G : Type} [AddCommGroup G] [DecidableEq G] :
    ∀ (k : Nat), k ≤ 9 → ∀ (A : Finset G), (0 : G) ∉ A → A.card = k → Sequenceable A := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk9 A h0 hcard
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · exact OMA.R_arxiv_2205_12017_R1.small A h0 (by omega)
    rcases Nat.lt_or_ge k 4 with h4 | h4
    · exact sequenceable_card_three A h0 (by omega)
    by_contra hns
    obtain ⟨m, P, hPlen, hPnd, hPsub, hPpair, hRnoinv⟩ := extract_inv_pairs_aux k A hcard h0
    by_cases hm0 : m = 0
    · subst hm0
      have hPnil : P = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hPnil
      have hnoinv : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ 0 := by simpa using hRnoinv
      by_cases hclosed : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∈ insert 0 A
      · exact hns (sequenceable_of_closed_no_inv A h0 (by omega) (by omega) hnoinv hclosed)
      · push Not at hclosed
        rcases hclosed with ⟨a0, ha0, a1, ha1, ha01, hnot_mem⟩
        let A' : Finset G := insert (a0 + a1) ((A.erase a0).erase a1)
        have ha1_er : a1 ∈ A.erase a0 := Finset.mem_erase.mpr ⟨ha01.symm, ha1⟩
        have hsum_not_er : a0 + a1 ∉ (A.erase a0).erase a1 := fun h =>
          hnot_mem (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
        have h0' : (0 : G) ∉ A' := by
          intro h
          rcases Finset.mem_insert.mp h with h0eq | hmem
          · exact hnot_mem (h0eq ▸ Finset.mem_insert_self 0 A)
          · exact h0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
        have hcard' : A'.card = k - 1 := by
          dsimp only [A']
          rw [Finset.card_insert_of_notMem hsum_not_er, Finset.card_erase_of_mem ha1_er,
            Finset.card_erase_of_mem ha0, hcard]
          omega
        obtain ⟨L0, hL0_nd, hL0_fin, hL0_seq⟩ := ih (k - 1) (by omega) (by omega) A' h0' hcard'
        obtain ⟨pos, a, hpos_half, hvalid⟩ :=
          caseB_validCfg h0 hcard h4 hk9 hnoinv ha0 ha1 ha01 hnot_mem hL0_nd hL0_fin hL0_seq hns
        exact cert_refute { k := k, m := 0, zs := decide (∑ x ∈ A, x = 0), pos := pos } a
          hvalid h4 hk9 (by dsimp only; omega) (by simpa using hpos_half) (by simp) (by simp)
    · have hm1 : 1 ≤ m := by omega
      have h2m_le : 2 * m ≤ k := by
        have := Finset.card_le_card hPsub
        rw [List.toFinset_card_of_nodup hPnd, hPlen, hcard] at this
        exact this
      have hR0 : (0 : G) ∉ A \ P.toFinset := fun h => h0 (Finset.mem_sdiff.mp h).1
      have hRcard : (A \ P.toFinset).card = k - 2 * m := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub,
          List.toFinset_card_of_nodup hPnd, hPlen, hcard]
      obtain ⟨L', hLnd, hLfin, hLseq⟩ := ih (k - 2 * m) (by omega) (by omega) (A \ P.toFinset) hR0 hRcard
      obtain ⟨hvalid, h2m, hzs0, hzs1⟩ :=
        exactM_validCfg h0 hcard h4 hk9 hm1 hPlen hPnd hPsub hPpair hRnoinv hLnd hLfin hLseq hns
      exact cert_refute { k := k, m := m, zs := decide (∑ x ∈ A, x = 0), pos := 0 }
        (fun i => (P ++ L').getD i 0) hvalid h4 hk9 h2m (by simp [hm0]) hzs0 hzs1

end Seq9Proof

theorem OMA.solution : OMA.R_arxiv_2205_12017_R1.H2 := by
  intro G _ _ A h0 _ h9
  exact Seq9Proof.sequenceable_le_nine A.card h9 A h0 rfl
