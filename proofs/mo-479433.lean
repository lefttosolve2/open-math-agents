import OMAStatements.S_mo_479433
import Mathlib

open Set Cardinal OMA.S_mo_479433

universe u

private abbrev Index := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType

private lemma index_card : #(Index.{u}) = Cardinal.aleph 1 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

private noncomputable def rank (b : Index.{u}) : Set.Iio b ↪ ℕ := by
  haveI : Countable (Set.Iio b) := Cardinal.mk_le_aleph0_iff.mp
    (Cardinal.lt_aleph_one_iff.mp (Cardinal.mk_Iio_toType_ord_lt b))
  exact (nonempty_embedding_nat _).some

private noncomputable def weight (a b : Index.{u}) : ℝ := by
  classical
  exact if h : a < b then 1 / ((rank b ⟨a,h⟩ : ℝ) + 1) else 1

private lemma weight_pos (a b : Index.{u}) : 0 < weight a b := by
  unfold weight
  split <;> positivity

private noncomputable def bump {S : Type u} (e : Index.{u} ↪ S)
    (a b : Index.{u}) : Vectors S := by
  classical
  let f (s : S) := if s = e a ∨ s = e b then weight a b else 0
  exact ⟨f, ((finite_singleton (e a)).union (finite_singleton (e b))).subset
    (fun s hs => by
      change s = e a ∨ s = e b
      exact of_not_not fun hn => hs (if_neg hn))⟩

private lemma large_rank (U : Set (Index.{u})) (hU : ¬ U.Countable) (n : ℕ) :
    ∃ a ∈ U, ∃ b ∈ U, ∃ h : a < b, n ≤ rank b ⟨a,h⟩ := by
  classical
  have : Infinite U := not_finite_iff_infinite.mp fun h =>
    hU ((Set.finite_coe_iff.mp h).countable)
  obtain ⟨s, hs⟩ := Finset.exists_card_eq (α := U) (n+2)
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  let b := s.max' hsne
  have hb : b ∈ s := Finset.max'_mem _ _
  have hlt (a : s.erase b) : (a.val.val : Index.{u}) < b.val := by
    have ha := Finset.mem_erase.mp a.property
    exact (show a.val < b from lt_of_le_of_ne (s.le_max' _ ha.2) ha.1)
  by_contra! h
  let f (a : s.erase b) : Fin n :=
    ⟨rank b.val ⟨a.val.val, hlt a⟩, h a.val.val a.val.property b.val b.property (hlt a)⟩
  have hi : Function.Injective f := by
    intro x y hxy
    have hr := (rank b.val).injective (congrArg Fin.val hxy)
    have huv := congrArg (fun z : Set.Iio b.val => (z : Index)) hr
    exact Subtype.ext (Subtype.ext huv)
  have hcard := Fintype.card_le_of_injective f hi
  simp [Finset.card_erase_of_mem hb, hs] at hcard

theorem OMA.solution : type_of% @OMA.S_mo_479433.main := by
  intro S _
  classical
  have hcard : #(Index) ≤ #S := index_card.le.trans (Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_mk)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
  let Bad : Set (Vectors S) := {v | ∃ a b : Index, a < b ∧ v = bump e a b}
  refine ⟨Badᶜ, ?_, ?_, ?_⟩
  · rintro ⟨a,b,_,hab⟩
    have h := congrArg (fun v : Vectors S => v.val (e a)) hab
    exact (weight_pos a b).ne' (by simpa [zeroVector, bump] using h.symm)
  · intro I
    rw [preimage_compl]
    let E := e ⁻¹' (↑I : Set S)
    have hE : E.Finite := I.finite_toSet.preimage_embedding e
    let pull (p : Index × Index) : I → ℝ := fun i => (bump e p.1 p.2).val i
    refine (Set.Finite.isClosed ((hE.prod hE).image pull |>.subset ?_)).isOpen_compl
    intro x hx
    obtain ⟨a,b,_,hab⟩ := hx
    have h_mem (s : S) (hs : s = e a ∨ s = e b) : s ∈ I := by
      by_contra h
      have heq := congrArg (fun v : Vectors S => v.val s) hab
      simp [includeFinite, bump, h, hs] at heq
      exact (weight_pos a b).ne' heq.symm
    refine ⟨(a,b), ⟨h_mem _ (.inl rfl), h_mem _ (.inr rfl)⟩, ?_⟩
    funext i
    have hi := congrArg (fun v : Vectors S => v.val i.val) hab
    simpa [pull, includeFinite, i.property] using hi.symm
  · intro ε hε
    let U (n : ℕ) : Set Index := {s | 1 / ((n:ℝ)+1) < ε (e s)}
    have hUn : ∃ n, ¬ (U n).Countable := by
      by_contra! h
      have hall : (⋃ n, U n) = Set.univ := by
        apply eq_univ_of_forall
        intro s
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hε (e s))
        exact mem_iUnion.mpr ⟨n, hn⟩
      have ht := Set.countable_iUnion h
      rw [hall, ← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_univ, index_card] at ht
      exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) ht
    obtain ⟨n, hn⟩ := hUn
    obtain ⟨a, ha, b, hb, hab, hr⟩ := large_rank (U n) hn n
    have hw : weight a b ≤ 1 / ((n:ℝ)+1) := by
      simp only [weight, dif_pos hab]
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add_left (by exact_mod_cast hr) _
    refine ⟨bump e a b, ?_, ?_⟩
    · intro s
      change |if s = e a ∨ s = e b then weight a b else 0| < ε s
      split_ifs with h
      · rw [abs_of_pos (weight_pos a b)]
        rcases h with rfl | rfl
        · exact hw.trans_lt ha
        · exact hw.trans_lt hb
      · simpa using hε s
    · exact not_not_intro ⟨a,b,hab,rfl⟩
