import CornerTilesBoundary

/-! A marked sixfold point requires an upright and an inverted tile of each vertex label.
The three outer-corner tiles and four further extremal tiles are unavailable for a fixed label. -/

open Set OMA.S_oeis_a290653
namespace TriLower

private theorem sum_injective {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (avoid : ∀ a b, f a ≠ g b) :
    Function.Injective (Sum.elim f g) := by
  rintro (a|b) (c|d) h
  · exact congrArg Sum.inl (hf h)
  · exact (avoid _ _ h).elim
  · exact (avoid _ _ h.symm).elim
  · exact congrArg Sum.inr (hg h)

/-- A nonempty set of k distinct sixfold points in an arbitrary real-sided equilateral
triangle dissection requires at least 2k+7 tiles. -/
theorem positive_sixfold_boundary_bound {n k : ℕ} (hk : 0<k) {L : ℝ} {S : Set Plane}
    {s : Fin n → ℝ} {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i,T i)=S)
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) (p : Fin k ↪ Plane)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ a, p j ∈ (T (J a)).extremePoints ℝ) : 2*k+7≤n := by
  classical
  have nlarge : 2≤n := by
    obtain ⟨J,_⟩ := six ⟨0,hk⟩
    have size := Fintype.card_le_of_injective J J.injective
    simp only [Fintype.card_fin] at size
    omega
  obtain ⟨b,owner,tile,_,sub,boundary⟩ := corner_tiles_boundary nlarge outer shape cover apart
  choose J extreme using six
  have sectors (j : Fin k) := sixfold_sectors shape apart tile (J j) (extreme j)
  have positive (j : Fin k) (r : Fin 3) := sixfold_positive_coords tile sub (sectors j) r
  choose pick signEq pointEq using sectors
  have avoid_owner (j : Fin k) (z : Bool) (r c : Fin 3) : pick j z r ≠ owner c := by
    intro eq
    obtain ⟨l,hl⟩ := boundary c r
    rw [←eq,pointEq] at hl
    exact (positive j l).ne' hl
  have vertex_inj (i : Fin n) : Function.Injective (tile i).vertex := by
    intro r t eq
    by_contra ne
    have coords := congrArg (b.coord r) eq
    simp only [(tile i).vertex_coord,if_true,if_neg ne,add_zero] at coords
    exact (tile i).signed_ne_zero (by linarith)
  let marked (h : Bool × Fin k) := pick h.2 h.1 0
  have marked_injective : Function.Injective marked := by
    rintro ⟨z,i⟩ ⟨w,j⟩ e
    have eq : pick i z 0 = pick j w 0 := e
    obtain rfl : z=w := (signEq i z 0).symm.trans (eq ▸ signEq j w 0)
    have same := (pointEq i z 0).symm.trans (eq ▸ pointEq j z 0)
    exact Prod.ext rfl (p.injective same)
  let value (j : Fin k) := b.coord 0 (p j)
  have nonempty : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ value nonempty
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ value nonempty
  let endpt (z : Bool) := if z then hi else lo
  let extra (v : Bool × Fin 2) := pick (endpt v.1) v.1 v.2.succ
  have extra_injective : Function.Injective extra := by
    rintro ⟨z,i⟩ ⟨w,j⟩ e
    have eq : pick (endpt z) z i.succ = pick (endpt w) w j.succ := e
    obtain rfl : z=w := (signEq (endpt z) z i.succ).symm.trans
      ((congrArg (fun l => (tile l).upright) eq).trans (signEq (endpt w) w j.succ))
    have a := pointEq (endpt z) z i.succ
    have d := pointEq (endpt z) z j.succ
    rw [eq] at a
    exact Prod.ext rfl (Fin.succ_injective _ ((vertex_inj _ ) (a.trans d.symm)))
  have outside (h : Bool × Fin k) (v : Bool × Fin 2) : marked h ≠ extra v := by
    rintro eq
    have m : (tile (extra v)).vertex 0 = p h.2 := eq ▸ pointEq h.2 h.1 0
    have e := pointEq (endpt v.1) v.1 v.2.succ
    change (tile (extra v)).vertex v.2.succ = p (endpt v.1) at e
    have cm := congrArg (b.coord 0) m
    have ce := congrArg (b.coord 0) e
    simp only [(tile (extra v)).vertex_coord,if_true,if_neg (Fin.succ_ne_zero _).symm,add_zero] at cm ce
    have sgn : (tile (extra v)).upright = v.1 := signEq _ _ _
    have high := hhi h.2 (Finset.mem_univ _)
    have low := hlo h.2 (Finset.mem_univ _)
    rcases v with ⟨z,r⟩
    cases z
    · have neg : (tile (extra (false,r))).signedWidth<0 := by
        cases t : tile (extra (false,r)) with
        | inl U => rw [t] at sgn; contradiction
        | inr W => exact neg_neg_of_pos W.pos
      dsimp [value,endpt] at ce low
      linarith
    · have pos : 0<(tile (extra (true,r))).signedWidth := by
        cases t : tile (extra (true,r)) with
        | inl U => exact U.pos
        | inr W => rw [t] at sgn; contradiction
      dsimp [value,endpt] at ce high
      linarith
  have free : ∀ z c, Sum.elim marked extra z ≠ owner c := by
    rintro (⟨w,i⟩|⟨w,r⟩) c <;> exact avoid_owner _ _ _ c
  have inj := sum_injective (sum_injective marked_injective extra_injective outside) owner.injective free
  have count := Fintype.card_le_of_injective _ inj
  simpa [Fintype.card_bool] using count

/-- Uniform bound including unmarked nontrivial dissections. -/
theorem real_sixfold_boundary_bound {n k : ℕ} (hn : 2≤n) {L : ℝ} {S : Set Plane}
    {s : Fin n → ℝ} {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i,T i)=S)
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) (p : Fin k ↪ Plane)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ a, p j ∈ (T (J a)).extremePoints ℝ) : 2*k+4≤n := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · obtain ⟨_,_,_,four,_,_⟩ := corner_tiles_boundary hn outer shape cover apart
    simpa using four
  · have strong := positive_sixfold_boundary_bound pos outer shape cover apart p six
    omega

/-- The universal +7 estimate includes k=0 for every nontrivial perfect dissection. -/
theorem HasManySixfoldVertices.boundary_bound {n k : ℕ} (hn : 2≤n) (h : HasManySixfoldVertices n k) :
    2*k+7≤n := by
  classical
  obtain ⟨D,S,s,T,outer,shape,cover,apart,perfect,p,six⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · have dissection : HasPerfectDissection n := ⟨D,S,s,T,outer,shape,cover,apart,perfect⟩
    have h15 := least_perfect_dissection.2 ⟨hn,dissection⟩
    omega
  · apply positive_sixfold_boundary_bound pos outer shape cover apart p
    intro j
    let I := {i : Fin n // p j ∈ (T i).extremePoints ℝ}
    have card : Fintype.card I = 6 := by simpa [I,Nat.card_eq_fintype_card] using six j
    let e : Fin 6 ≃ I := (Fintype.equivFinOfCardEq card).symm
    exact ⟨⟨fun u => (e u).val,fun i l eq => e.injective (Subtype.ext eq)⟩,fun u => (e u).property⟩

end TriLower
