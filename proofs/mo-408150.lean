import OMAStatements.S_mo_408150

open Finset
open scoped BigOperators

private abbrev Vertex := Fin 7
private abbrev Block := Finset Vertex

private def through (B : Finset Block) (P : Block) : Finset Block :=
  B.filter (P ⊆ ·)

private lemma mem_through {B : Finset Block} {P S : Block} :
    S ∈ through B P ↔ S ∈ B ∧ P ⊆ S := mem_filter

private lemma sum_extensions (B : Finset Block) (hB : ∀ S ∈ B, S.card = 4) (P : Block) :
    (∑ x ∈ Pᶜ, (through B (insert x P)).card) = (through B P).card * (4 - P.card) := by
  have hfilter (x : Vertex) :
      through B (insert x P) = (through B P).filter (x ∈ ·) := by
    ext S
    simp only [mem_through, mem_filter, insert_subset_iff]
    tauto
  have hcount (x : Vertex) :
      (through B (insert x P)).card =
        ∑ S ∈ through B P, if x ∈ S then 1 else 0 := by
    rw [hfilter]
    exact (sum_boole (R := ℕ) (x ∈ ·) (through B P)).symm
  simp_rw [hcount]
  rw [sum_comm]
  calc
    _ = ∑ S ∈ through B P, (S \ P).card := by
      refine sum_congr rfl fun S _ => ?_
      have heq : Pᶜ.filter (· ∈ S) = S \ P := by
        ext x
        simp [and_comm]
      exact (sum_boole (R := ℕ) (· ∈ S) Pᶜ).trans (congrArg card heq)
    _ = ∑ _S ∈ through B P, (4 - P.card) := by
      exact sum_congr rfl fun S hS => by
        rw [card_sdiff_of_subset (mem_through.mp hS).2, hB S (mem_through.mp hS).1]
    _ = _ := by simp

private lemma cover_impossible (B : Finset Block) (hcard : B.card = 11)
    (hB : ∀ S ∈ B, S.card = 4)
    (hcover : ∀ T : Block, T.card = 3 → ∃ S ∈ B, T ⊆ S) : False := by
  -- The blocks through a pair must cover the other five vertices.
  have pair_lower (P : Block) (hP : P.card = 2) : 3 ≤ (through B P).card := by
    have hsub : Pᶜ ⊆ (through B P).biUnion (· \ P) := by
      intro x hx
      obtain ⟨S, hS, hTS⟩ := hcover (insert x P) (by
        rw [card_insert_of_notMem (mem_compl.mp hx), hP])
      obtain ⟨hxS, hPS⟩ := insert_subset_iff.mp hTS
      exact mem_biUnion.mpr ⟨S, mem_through.mpr ⟨hS, hPS⟩,
        mem_sdiff.mpr ⟨hxS, mem_compl.mp hx⟩⟩
    have hsum :
        (∑ S ∈ through B P, (S \ P).card) = (through B P).card * 2 := by
      calc
        _ = ∑ _S ∈ through B P, 2 := by
          refine sum_congr rfl fun S hS => ?_
          rw [card_sdiff_of_subset (mem_through.mp hS).2, hB S (mem_through.mp hS).1, hP]
        _ = _ := by simp
    have hcompl : (Pᶜ : Block).card = 5 := by simp [card_compl, hP]
    have := (card_le_card hsub).trans card_biUnion_le
    rw [hcompl, hsum] at this
    omega
  let d (x : Vertex) := (through B {x}).card
  let p (x y : Vertex) := (through B {x, y}).card
  have psymm (x y : Vertex) : p x y = p y x := by simp [p, pair_comm]
  have plower (x y : Vertex) (hxy : x ≠ y) : 3 ≤ p x y :=
    pair_lower _ (by simp [card_insert_of_notMem, hxy])
  have psum (x : Vertex) : (∑ y ∈ ({x}ᶜ : Block), p x y) = 3 * d x := by
    simpa [p, d, pair_comm, mul_comm] using sum_extensions B hB ({x} : Block)
  have dlower (x : Vertex) : 6 ≤ d x := by
    have h := sum_le_sum (fun y (hy : y ∈ ({x}ᶜ : Block)) =>
      plower x y (Ne.symm (by simpa using hy)))
    rw [psum, sum_const, card_compl] at h
    simp at h
    omega
  have dsum : (∑ x : Vertex, d x) = 44 := by
    simpa [d, through, hcard] using sum_extensions B hB (∅ : Block)
  have pexact (x y : Vertex) (hd : d x = 6) (hxy : x ≠ y) : p x y = 3 := by
    have hy : y ∈ ({x}ᶜ : Block) := by simpa using hxy.symm
    by_contra hne
    have h := sum_lt_sum
      (fun z (hz : z ∈ ({x}ᶜ : Block)) => plower x z (Ne.symm (by simpa using hz)))
      ⟨y, hy, lt_of_le_of_ne (plower x y hxy) (Ne.symm hne)⟩
    rw [psum, hd, sum_const, card_compl] at h
    simp at h
  -- The 44 vertex incidences force exactly two vertices of degree seven.
  obtain ⟨a, ha⟩ : ∃ a, 6 < d a := by
    by_contra! h
    have hle := sum_le_sum (fun x (_ : x ∈ (univ : Block)) => h x)
    simp [dsum] at hle
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ 6 < d b := by
    by_contra! h
    have hs : ∀ y ∈ ({a}ᶜ : Block), p a y = 3 := by
      intro y hy
      have hya : y ≠ a := by simpa using hy
      rw [psymm, pexact y a (le_antisymm (h y hya) (dlower y)) hya]
    have heq := sum_congr (rfl : ({a}ᶜ : Block) = _) hs
    rw [psum, sum_const, card_compl] at heq
    simp at heq
    omega
  let L : Block := {a, b}ᶜ
  have hpair : ({a, b} : Block).card = 2 := by simp [card_insert_of_notMem, hba.symm]
  have hL : L.card = 5 := by
    change ({a, b}ᶜ : Block).card = 5
    rw [card_compl, hpair]
    decide
  have hsplit : (∑ x ∈ L, d x) + (d a + d b) = 44 := by
    have h := sum_sdiff (s₁ := ({a, b} : Block)) (s₂ := (univ : Block))
      (f := d) (subset_univ _)
    simpa [L, compl_eq_univ_sdiff, dsum, hba.symm] using h
  have h30 : 30 ≤ (∑ x ∈ L, d x) := by
    simpa [hL] using sum_le_sum (fun x (_ : x ∈ L) => dlower x)
  have hda : d a = 7 := by omega
  have hdb : d b = 7 := by omega
  have hlow (x : Vertex) (hx : x ∈ L) : d x = 6 := by
    by_contra hne
    have h := sum_lt_sum (fun y (_ : y ∈ L) => dlower y)
      ⟨x, hx, lt_of_le_of_ne (dlower x) (Ne.symm hne)⟩
    simp [hL] at h
    omega
  have hpab : p a b = 6 := by
    have hL' : L = ({a}ᶜ : Block).erase b := by
      ext y
      simp [L, and_comm]
    have h := sum_erase_add (s := ({a}ᶜ : Block)) (f := p a)
      (show b ∈ ({a}ᶜ : Block) by simpa using hba)
    rw [← hL', psum, hda] at h
    have heq : (∑ y ∈ L, p a y) = 15 := by
      calc
        _ = ∑ _y ∈ L, 3 := by
          refine sum_congr rfl fun y hy => ?_
          have hya : y ≠ a := fun e => (mem_compl.mp hy) (by simp [e])
          rw [psymm, pexact y a (hlow y hy) hya]
        _ = _ := by simp [hL]
    omega
  let U := through B {a} ∪ through B {b}
  let N := B \ U
  have hU : U.card = 8 := by
    have hi : through B {a} ∩ through B {b} = through B {a, b} := by
      ext S
      simp only [mem_inter, mem_through, insert_subset_iff, singleton_subset_iff]
      tauto
    have h := card_union_add_card_inter (through B {a}) (through B {b})
    rw [hi] at h
    change U.card + p a b = d a + d b at h
    omega
  have hN : N.card = 3 := by
    have hsub : U ⊆ B := by
      intro S hS
      rcases mem_union.mp hS with h | h <;> exact (mem_through.mp h).1
    rw [card_sdiff_of_subset hsub, hcard, hU]
  have hnsub (S : Block) (hS : S ∈ N) : S ⊆ L := by
    intro x hx
    have ⟨hSB, hSU⟩ := mem_sdiff.mp hS
    simp only [L, mem_compl, mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact hSU (mem_union_left _ (mem_through.mpr ⟨hSB, singleton_subset_iff.mpr hx⟩))
    · exact hSU (mem_union_right _ (mem_through.mpr ⟨hSB, singleton_subset_iff.mpr hx⟩))
  -- The three blocks avoiding a and b share a pair. Those blocks exhaust the
  -- degree of that pair, so adjoining a gives an uncovered triple.
  let M := N.biUnion (L \ ·)
  have hM : M.card ≤ 3 := by
    have h : (∑ S ∈ N, (L \ S).card) = 3 := by
      calc
        _ = ∑ _S ∈ N, 1 := by
          refine sum_congr rfl fun S hS => ?_
          rw [card_sdiff_of_subset (hnsub S hS), hL, hB S (mem_sdiff.mp hS).1]
        _ = _ := by simp [hN]
    exact card_biUnion_le.trans_eq h
  have hML : M ⊆ L := by
    intro x hx
    obtain ⟨S, _, hxS⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hxS).1
  obtain ⟨P, hPsub, hP⟩ := exists_subset_card_eq (s := L \ M) (n := 2) (by
    rw [card_sdiff_of_subset hML, hL]
    omega)
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hP
  have hxL : x ∈ L := (mem_sdiff.mp (hPsub (by simp))).1
  have hpxy : (through B {x, y}).card = 3 := pexact x y (hlow x hxL) hxy
  have hNP : N ⊆ through B {x, y} := by
    intro S hS
    refine mem_through.mpr ⟨(mem_sdiff.mp hS).1, ?_⟩
    intro z hz
    have ⟨hzL, hzM⟩ := mem_sdiff.mp (hPsub hz)
    by_contra hzS
    exact hzM (mem_biUnion.mpr ⟨S, hS, mem_sdiff.mpr ⟨hzL, hzS⟩⟩)
  have heq := eq_of_subset_of_card_le hNP (by omega)
  have hanot : a ∉ ({x, y} : Block) := fun h => (mem_compl.mp (mem_sdiff.mp (hPsub h)).1) (by simp)
  obtain ⟨S, hS, hAS⟩ := hcover (insert a {x, y}) (by rw [card_insert_of_notMem hanot, hP])
  obtain ⟨haS, hPS⟩ := insert_subset_iff.mp hAS
  have hSN : S ∈ N := heq ▸ mem_through.mpr ⟨hS, hPS⟩
  exact (mem_compl.mp (hnsub S hSN haS)) (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_408150.main := by
  classical
  intro H hV hE hu
  by_contra hn
  let E := (Set.toFinite H.edgeSet).toFinset.image
    (fun e => (Set.toFinite e).toFinset)
  have hEc : E.card = 24 := by
    rw [card_image_of_injective]
    · exact ENat.natCast_inj.mp ((Set.Finite.encard_eq_coe_toFinset_card _).symm.trans hE)
    · intro e f hef
      simpa using congrArg (fun s : Block => (s : Set Vertex)) hef
  have hmem (e : Block) : e ∈ E ↔ (e : Set Vertex) ∈ H.edgeSet := by
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      simpa using hf
    · intro he
      refine mem_image.mpr ⟨(e : Set Vertex), by simpa using he, ?_⟩
      ext x
      exact Set.Finite.mem_toFinset _
  -- Complements of missing edges must cover all triples if there is no tetrahedron.
  let F := univ.powersetCard 3 \ E
  have hF : F.card = 11 := by
    have hsub : E ⊆ univ.powersetCard 3 := by
      intro e he
      have hec := hu _ ((hmem e).mp he)
      rw [Set.encard_coe_eq_coe_finsetCard] at hec
      exact mem_powersetCard_univ.mpr (ENat.natCast_inj.mp hec)
    rw [card_sdiff_of_subset hsub, hEc, card_powersetCard]
    decide
  let B := F.image (fun S : Block => Sᶜ)
  have hBc : B.card = 11 := by
    rw [card_image_of_injective _ compl_injective, hF]
  have hB (S : Block) (hS : S ∈ B) : S.card = 4 := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hS
    simp [card_compl, mem_powersetCard_univ.mp (mem_sdiff.mp he).1]
  refine cover_impossible B hBc hB fun T hT => ?_
  by_contra hno
  apply hn
  have hQc : (Tᶜ : Block).card = 4 := by simp [card_compl, hT]
  refine ⟨↑(Tᶜ : Block), by rw [Set.encard_coe_eq_coe_finsetCard, hQc]; rfl, by simp [hV], ?_⟩
  intro e hes hec
  let s := (Set.toFinite e).toFinset
  have hsc : s.card = 3 :=
    ENat.natCast_inj.mp ((Set.Finite.encard_eq_coe_toFinset_card _).symm.trans hec)
  have hs : s ⊆ Tᶜ := by simpa [s, ← coe_subset] using hes
  by_contra hnot
  have hsF : s ∈ F := mem_sdiff.mpr ⟨mem_powersetCard_univ.mpr hsc, fun he =>
    hnot (by simpa [s] using (hmem s).mp he)⟩
  exact hno ⟨sᶜ, mem_image_of_mem _ hsF, subset_compl_comm.mp hs⟩
