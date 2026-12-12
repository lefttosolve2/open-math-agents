import OMAStatements.S_mse_69325

open scoped BigOperators
open OMA.S_mse_69325

private def g0 : Option (ZMod 5) → Golfer → ZMod 5
  | none, p => p.1
  | some a, p => p.2 - a * p.1

private lemma g0_none (p : Golfer) : g0 none p = p.1 := rfl

private lemma g0_some (a : ZMod 5) (p : Golfer) :
    g0 (some a) p = p.2 - a * p.1 := rfl

private def equivFst (b : ZMod 5) : ZMod 5 ≃ {p : Golfer // p.1 = b} where
  toFun y := ⟨(b, y), rfl⟩
  invFun p := p.1.2
  left_inv y := rfl
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    have hx : x = b := hp
    simp [hx]

private def equivSome (a b : ZMod 5) :
    ZMod 5 ≃ {p : Golfer // p.2 - a * p.1 = b} where
  toFun x := ⟨(x, b + a * x), by ring⟩
  invFun p := p.1.1
  left_inv x := rfl
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    have hy : b + a * x = y := by
      calc
        b + a * x = (y - a * x) + a * x := by rw [← hp]
        _ = y := by ring
    simp [hy]

private lemma card_zmod5 : Fintype.card (ZMod 5) = 5 := by decide

private lemma card_Golfer : Fintype.card Golfer = 25 := by
  change Fintype.card (ZMod 5 × ZMod 5) = 25
  rw [Fintype.card_prod, card_zmod5]

private lemma fiber_fst (b : ZMod 5) :
    (Finset.univ.filter (fun p : Golfer => p.1 = b)).card = 5 := by
  rw [← Fintype.card_subtype (fun p : Golfer => p.1 = b)]
  rw [← Fintype.card_congr (equivFst b)]
  exact card_zmod5

private lemma fiber_some (a b : ZMod 5) :
    (Finset.univ.filter (fun p : Golfer => p.2 - a * p.1 = b)).card = 5 := by
  rw [← Fintype.card_subtype (fun p : Golfer => p.2 - a * p.1 = b)]
  rw [← Fintype.card_congr (equivSome a b)]
  exact card_zmod5

private lemma fiber_none (b : ZMod 5) :
    (Finset.univ.filter (fun p : Golfer => g0 none p = b)).card = 5 := by
  have key : (Finset.univ.filter (fun p : Golfer => g0 none p = b)) =
      (Finset.univ.filter (fun p : Golfer => p.1 = b)) := by
    apply Finset.filter_congr
    intro p _
    simp [g0_none]
  rw [key]
  exact fiber_fst b

private lemma fiber_some_g (a b : ZMod 5) :
    (Finset.univ.filter (fun p : Golfer => g0 (some a) p = b)).card = 5 := by
  have key : (Finset.univ.filter (fun p : Golfer => g0 (some a) p = b)) =
      (Finset.univ.filter (fun p : Golfer => p.2 - a * p.1 = b)) := by
    apply Finset.filter_congr
    intro p _
    simp [g0_some]
  rw [key]
  exact fiber_some a b

private lemma valid_g0 : valid g0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  constructor
  · intro d b
    cases d with
    | none => exact fiber_none b
    | some a => exact fiber_some_g a b
  · intro d e hde p q hp hq
    cases d with
    | none =>
        cases e with
        | none => exact (hde rfl).elim
        | some a =>
            simp [g0] at hp hq
            have hx : p.1 = q.1 := hp
            have hy : p.2 = q.2 := by
              have h := hq
              rw [hx] at h
              calc
                p.2 = (p.2 - a * q.1) + a * q.1 := by ring
                _ = (q.2 - a * q.1) + a * q.1 := by rw [h]
                _ = q.2 := by ring
            exact Prod.ext hx hy
    | some a =>
        cases e with
        | none =>
            simp [g0] at hp hq
            have hx : p.1 = q.1 := hq
            have hy : p.2 = q.2 := by
              have h := hp
              rw [hx] at h
              calc
                p.2 = (p.2 - a * q.1) + a * q.1 := by ring
                _ = (q.2 - a * q.1) + a * q.1 := by rw [h]
                _ = q.2 := by ring
            exact Prod.ext hx hy
        | some b =>
            have hab : a ≠ b := by
              intro h
              apply hde
              rw [h]
            simp [g0] at hp hq
            have hdiff : (b - a) * (p.1 - q.1) = 0 := by
              calc
                (b - a) * (p.1 - q.1)
                    = (p.2 - a * p.1) - (p.2 - b * p.1) -
                        ((q.2 - a * q.1) - (q.2 - b * q.1)) := by ring
                _ = 0 := by rw [hp, hq]; ring
            have hba : b - a ≠ 0 := by
              intro h
              apply hab
              exact (sub_eq_zero.mp h).symm
            have hx : p.1 = q.1 := by
              have hz : p.1 - q.1 = 0 := (mul_eq_zero.mp hdiff).resolve_left hba
              exact sub_eq_zero.mp hz
            have hy : p.2 = q.2 := by
              have h := hp
              rw [hx] at h
              calc
                p.2 = (p.2 - a * q.1) + a * q.1 := by ring
                _ = (q.2 - a * q.1) + a * q.1 := by rw [h]
                _ = q.2 := by ring
            exact Prod.ext hx hy

private lemma upper_bound {D : Type} [Fintype D] (g : D → Golfer → ZMod 5)
    (hg : valid g) : Fintype.card D ≤ 6 := by
  classical
  let p0 : Golfer := (0, 0)
  let S : D → Finset Golfer := fun d =>
    (Finset.univ.filter (fun q : Golfer => g d q = g d p0)).erase p0
  have hS_card : ∀ d, (S d).card = 4 := by
    intro d
    change ((Finset.univ.filter (fun q : Golfer => g d q = g d p0)).erase p0).card = 4
    have hmem : p0 ∈ Finset.univ.filter (fun q : Golfer => g d q = g d p0) := by
      simp
    have hfiber : (Finset.univ.filter (fun q : Golfer => g d q = g d p0)).card = 5 :=
      hg.1 d (g d p0)
    rw [Finset.card_erase_of_mem hmem, hfiber]
  have hdisj : ∀ d ∈ (Finset.univ : Finset D), ∀ e ∈ (Finset.univ : Finset D),
      d ≠ e → Disjoint (S d) (S e) := by
    intro d _ e _ hde
    rw [Finset.disjoint_left]
    intro q hq_d hq_e
    have hq_d' : q ∈ (Finset.univ.filter (fun r : Golfer => g d r = g d p0)).erase p0 := by
      simpa [S] using hq_d
    have hq_e' : q ∈ (Finset.univ.filter (fun r : Golfer => g e r = g e p0)).erase p0 := by
      simpa [S] using hq_e
    have hqd : g d q = g d p0 :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hq_d').2).2
    have hqe : g e q = g e p0 :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hq_e').2).2
    have hq_ne : q ≠ p0 := (Finset.mem_erase.mp hq_d').1
    have hsame : p0 = q := hg.2 d e hde p0 q hqd.symm hqe.symm
    exact hq_ne hsame.symm
  have hcard_union : (Finset.univ.biUnion S).card = Fintype.card D * 4 := by
    calc
      (Finset.univ.biUnion S).card = ∑ d : D, (S d).card := by
        exact Finset.card_biUnion hdisj
      _ = ∑ d : D, 4 := by
        simp [hS_card]
      _ = Fintype.card D * 4 := by
        simp
  have hsub : (Finset.univ.biUnion S) ⊆ (Finset.univ.erase p0 : Finset Golfer) := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨d, _, hqd⟩
    have hqd' : q ∈ (Finset.univ.filter (fun r : Golfer => g d r = g d p0)).erase p0 := by
      simpa [S] using hqd
    have hq_ne : q ≠ p0 := (Finset.mem_erase.mp hqd').1
    exact Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_univ q⟩
  have hcard_sub : (Finset.univ.biUnion S).card ≤ (Finset.univ.erase p0 : Finset Golfer).card :=
    Finset.card_le_card hsub
  have hcard_erase : (Finset.univ.erase p0 : Finset Golfer).card = 24 := by
    have hmem : p0 ∈ (Finset.univ : Finset Golfer) := Finset.mem_univ p0
    rw [Finset.card_erase_of_mem hmem]
    simp [card_Golfer]
  rw [hcard_union, hcard_erase] at hcard_sub
  omega

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  change (∃ g : Option (ZMod 5) → Golfer → ZMod 5, valid g) ∧
    (∀ {D : Type} [Fintype D] (g : D → Golfer → ZMod 5),
      valid g → Fintype.card D ≤ 6)
  constructor
  · exact ⟨g0, valid_g0⟩
  · intro D _ g hg
    exact upper_bound g hg
