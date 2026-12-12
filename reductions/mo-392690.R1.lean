import OMAStatements.S_mo_392690

-- Reduction mo-392690.R1 of Computability of the "free envelope rank" of an endomorphism of a free group
-- Credit: @para1lel
-- Source: https://lefttosolve.com/p/mo-392690 (stabilization argument by @lozeio, note 908223)
-- Source: https://arxiv.org/abs/math/0610880 (finite enumeration of single-image envelopes)
-- Source: https://arxiv.org/abs/2403.09515 (Jaikin-Zapirain, compressed subgroups are inert)

namespace OMA.R_mo_392690_R1

open OMA.S_mo_392690

/-- Compute the minimum overgroup rank for one specified positive iterate. -/
def H1 : Prop :=
  ∃ rankAt : List (List (ℕ × Bool)) → ℕ → ℕ, Computable₂ rankAt ∧
    ∀ (n : ℕ) (words : Fin n → List (Fin n × Bool)) (j : ℕ), 0 < j →
      let φ : Monoid.End (FreeGroup (Fin n)) := FreeGroup.lift (fun i => FreeGroup.mk (words i))
      IsLeast {k | ∃ K : Subgroup (FreeGroup (Fin n)),
        (φ ^ j).range ≤ K ∧ Nonempty (K ≃* FreeGroup (Fin k))}
        (rankAt (encodeImages words) j)

/-- A minimum-rank free overgroup has intersections of no greater rank than
the other factor. This is the compressed-subgroup case of inertness. -/
def H2 : Prop :=
  ∀ (n h : ℕ) (A H : Subgroup (FreeGroup (Fin n))), A ≤ H →
    Nonempty (H ≃* FreeGroup (Fin h)) →
    (∀ (K : Subgroup (FreeGroup (Fin n))) (k : ℕ),
      A ≤ K → Nonempty (K ≃* FreeGroup (Fin k)) → h ≤ k) →
    ∀ (K : Subgroup (FreeGroup (Fin n))) (k : ℕ),
      Nonempty (K ≃* FreeGroup (Fin k)) → ∃ l ≤ k,
        Nonempty ((H ⊓ K : Subgroup (FreeGroup (Fin n))) ≃* FreeGroup (Fin l))

/-- If the image needs the full ambient rank, the endomorphism is an embedding
and its image is free of that rank. -/
def H3 : Prop :=
  ∀ (n : ℕ) (φ : Monoid.End (FreeGroup (Fin n))),
    (∀ (K : Subgroup (FreeGroup (Fin n))) (k : ℕ),
      φ.range ≤ K → Nonempty (K ≃* FreeGroup (Fin k)) → n ≤ k) →
    Function.Injective φ ∧ Nonempty (φ.range ≃* FreeGroup (Fin n))

private theorem range_pow_antitone {G : Type} [Group G] (φ : Monoid.End G) :
    Antitone (fun j : ℕ => (φ ^ j).range) := by
  apply antitone_nat_of_succ_le
  intro j _ hx
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hx
  exact MonoidHom.mem_range.mpr ⟨φ x, by rw [pow_succ]; rfl⟩

/-- The minimum rank is attained by a positive iterate. With intersection
inertness and the full-rank image criterion it is attained by iterate `n+1`. -/
theorem stable_rank_at_dimension_succ (intersect : H2) (full : H3) (n : ℕ)
    (φ : Monoid.End (FreeGroup (Fin n))) :
    ∃ (k : ℕ) (K : Subgroup (FreeGroup (Fin n))), (φ ^ (n + 1)).range ≤ K ∧
      Nonempty (K ≃* FreeGroup (Fin k)) ∧ ∀ l ∈ IterateEnvelopeRanks φ, k ≤ l := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let ranks := {h : ℕ | ∃ H : Subgroup (FreeGroup (Fin n)), φ.range ≤ H ∧
      Nonempty (H ≃* FreeGroup (Fin h))}
    have hn : n ∈ ranks := ⟨⊤, le_top, ⟨Subgroup.topEquiv⟩⟩
    let h := sInf ranks
    have hh : h ∈ ranks := Nat.sInf_mem ⟨n, hn⟩
    obtain ⟨H, hH, ⟨e⟩⟩ := hh
    have hmin (K : Subgroup (FreeGroup (Fin n))) (k : ℕ)
        (hK : φ.range ≤ K) (eK : Nonempty (K ≃* FreeGroup (Fin k))) : h ≤ k :=
      Nat.sInf_le (show k ∈ ranks from ⟨K, hK, eK⟩)
    have hle : h ≤ n := Nat.sInf_le hn
    by_cases hlt : h < n
    · let f : FreeGroup (Fin h) →* FreeGroup (Fin n) := H.subtype.comp e.symm.toMonoidHom
      have finj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
      have frange : f.range = H := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hx
          exact (e.symm y).property
        · intro hx
          apply MonoidHom.mem_range.mpr
          exact ⟨e ⟨x, hx⟩, by simp [f]⟩
      let ψ : Monoid.End (FreeGroup (Fin h)) := e.toMonoidHom.comp
        ((φ.comp f).codRestrict H (fun x => hH (MonoidHom.mem_range.mpr ⟨f x, rfl⟩)))
      have comm (x : FreeGroup (Fin h)) : f (ψ x) = φ (f x) := by
        let y : H := ⟨φ (f x), hH (MonoidHom.mem_range.mpr ⟨f x, rfl⟩)⟩
        change (e.symm (e y)).val = y.val
        rw [e.symm_apply_apply]
      have commute_pow (j : ℕ) (x : FreeGroup (Fin h)) : f ((ψ ^ j) x) = (φ ^ j) (f x) := by
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [pow_succ', pow_succ']
          change f (ψ ((ψ ^ j) x)) = φ ((φ ^ j) (f x))
          rw [comm, ihj]
      have push (j : ℕ) : ((ψ ^ j).range.map f) ≤ (φ ^ j).range := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
        obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp hy
        exact MonoidHom.mem_range.mpr ⟨f z, (commute_pow j z).symm⟩
      have pull (j : ℕ) : (φ ^ (j + 1)).range ≤ (ψ ^ j).range.map f := by
        intro x hx
        obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hx
        have hy : φ y ∈ f.range := frange.symm ▸ hH (MonoidHom.mem_range.mpr ⟨y, rfl⟩)
        obtain ⟨z, hz⟩ := MonoidHom.mem_range.mp hy
        refine Subgroup.mem_map.mpr ⟨(ψ ^ j) z, MonoidHom.mem_range.mpr ⟨z, rfl⟩, ?_⟩
        rw [commute_pow, hz, pow_succ]
        rfl
      obtain ⟨k, K, hK, heK, minK⟩ := ih h hlt ψ
      have hall : ∀ l ∈ IterateEnvelopeRanks φ, k ≤ l := by
        rintro l ⟨j, L, hj, hL, heL⟩
        obtain ⟨a, hal, hea⟩ := intersect n h φ.range H hH ⟨e⟩ hmin L l heL
        have hHL : H ⊓ L ≤ f.range := by rw [frange]; exact inf_le_left
        let S := (H ⊓ L).comap f
        have heS : Nonempty (S ≃* FreeGroup (Fin a)) := by
          obtain ⟨ea⟩ := hea
          exact ⟨(S.equivMapOfInjective f finj).trans
            ((MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self hHL)).trans ea)⟩
        have hS : (ψ ^ j).range ≤ S := by
          intro x hx
          change f x ∈ H ⊓ L
          have hm : f x ∈ ((ψ ^ j).range.map f) := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
          exact ⟨frange ▸ MonoidHom.mem_range.mpr ⟨x, rfl⟩, hL (push j hm)⟩
        exact (minK a ⟨j, S, hj, hS, heS⟩).trans hal
      refine ⟨k, K.map f, ?_, ?_, hall⟩
      · exact (range_pow_antitone φ (show h + 1 + 1 ≤ n + 1 by omega)).trans
          ((pull (h + 1)).trans (Subgroup.map_mono hK))
      · obtain ⟨ek⟩ := heK
        exact ⟨(K.equivMapOfInjective f finj).symm.trans ek⟩
    · have heq : h = n := Nat.le_antisymm hle (Nat.le_of_not_gt hlt)
      have hmin' (K : Subgroup (FreeGroup (Fin n))) (k : ℕ) (hK : φ.range ≤ K)
          (heK : Nonempty (K ≃* FreeGroup (Fin k))) : n ≤ k := heq ▸ hmin K k hK heK
      obtain ⟨injective, eRange⟩ := full n φ hmin'
      have lower (j : ℕ) (K : Subgroup (FreeGroup (Fin n))) (k : ℕ)
          (hK : (φ ^ (j + 1)).range ≤ K) (heK : Nonempty (K ≃* FreeGroup (Fin k))) : n ≤ k := by
        induction j generalizing K k with
        | zero => exact hmin' K k (by simpa only [zero_add, pow_one] using hK) heK
        | succ j ihj =>
          obtain ⟨a, hak, ea⟩ := intersect n n φ.range φ.range le_rfl eRange hmin' K k heK
          let S := (φ.range ⊓ K).comap φ
          have heS : Nonempty (S ≃* FreeGroup (Fin a)) := by
            obtain ⟨ea⟩ := ea
            exact ⟨(S.equivMapOfInjective φ injective).trans
              ((MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self inf_le_left)).trans ea)⟩
          have hS : (φ ^ (j + 1)).range ≤ S := by
            intro x hx
            obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hx
            change φ ((φ ^ (j + 1)) y) ∈ φ.range ⊓ K
            exact ⟨MonoidHom.mem_range.mpr ⟨_, rfl⟩,
              hK (MonoidHom.mem_range.mpr ⟨y, by rw [pow_succ']; rfl⟩)⟩
          exact (ihj S a hS heS).trans hak
      refine ⟨n, ⊤, le_top, ⟨Subgroup.topEquiv⟩, ?_⟩
      rintro k ⟨j, K, hj, hK, heK⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      exact lower j K k hK heK

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_392690.main := by
  intro h1 h2 h3
  obtain ⟨rankAt, hrank, spec⟩ := h1
  refine ⟨fun input => rankAt input (input.length + 1),
    hrank.comp Computable.id (Computable.succ.comp Computable.list_length), ?_⟩
  intro n words
  let φ : Monoid.End (FreeGroup (Fin n)) := FreeGroup.lift (fun i => FreeGroup.mk (words i))
  obtain ⟨k, K, hK, heK, least⟩ := stable_rank_at_dimension_succ h2 h3 n φ
  have hlen : (encodeImages words).length + 1 = n + 1 := by simp [encodeImages]
  simp only [hlen]
  have hr := spec n words (n + 1) (Nat.succ_pos _)
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, heS⟩ := hr.1
    exact ⟨n + 1, S, Nat.succ_pos _, hS, heS⟩
  · intro l hl
    exact (hr.2 ⟨K, hK, heK⟩).trans (least l hl)

end OMA.R_mo_392690_R1
