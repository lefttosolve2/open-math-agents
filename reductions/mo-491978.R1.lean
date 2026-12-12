import OMAStatements.S_mo_491978

/-!
Cornulier's finite-power criterion from the discussion of MathOverflow 491978:
finite subgroups surjecting onto arbitrarily large powers of a fixed finite
nonabelian simple group survive, in the sense needed for residual solvability,
in every finite-index subgroup. The remaining embedding hypothesis uses the
effective residual finiteness condition discussed by Rauzy, arXiv:2002.02540.
-/

namespace OMA.R_mo_491978_R1

open OMA.S_mo_491978

private theorem finite_solvable_of_residual {G : Type} [Group G] [Finite G]
    (hr : ResiduallySolvable G) : ∃ n, derivedSeries G n = ⊥ := by
  classical
  let _ := Fintype.ofFinite G
  let witness (g : G) : ℕ := if h : g ≠ 1 then (hr g h).choose else 0
  let n := Finset.univ.sup witness
  refine ⟨n, le_antisymm ?_ bot_le⟩
  intro g hg
  by_cases h : g = 1
  · exact h
  · exfalso
    have hw : witness g = (hr g h).choose := dif_pos h
    have hn : witness g ≤ n := Finset.le_sup (f := witness) (Finset.mem_univ g)
    rw [hw] at hn
    exact (hr g h).choose_spec (derivedSeries_antitone G hn hg)

private theorem perfect_derived (S : Type) [Group S] [Group.IsPerfect S] (n : ℕ) :
    derivedSeries S n = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [derivedSeries_succ, ih]
    exact (Group.isPerfect_def.mp (inferInstance : Group.IsPerfect S))

private theorem not_residual_of_simple_quotient {G S : Type} [Group G] [Group S]
    [Finite G] [Nontrivial S] [Group.IsPerfect S] (f : G →* S) (hf : Function.Surjective f) :
    ¬ ResiduallySolvable G := by
  intro hr
  obtain ⟨n, hn⟩ := finite_solvable_of_residual hr
  have eq := map_derivedSeries_eq hf n
  rw [hn, Subgroup.map_bot, perfect_derived] at eq
  exact bot_ne_top eq

private theorem residual_of_injective {G H : Type} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (h : ResiduallySolvable H) :
    ResiduallySolvable G := by
  intro g hg
  obtain ⟨n, hn⟩ := h (f g) (fun e => hg (hf (e.trans f.map_one.symm)))
  refine ⟨n, fun hm => hn (map_derivedSeries_le_derivedSeries f n ?_)⟩
  exact ⟨g, hm, rfl⟩

/-- An ambient group has finite subgroups with every finite power of `S` as a quotient. -/
private def HasFinitePowerQuotients (G S : Type) [Group G] [Group S] : Prop :=
  ∀ m : ℕ, ∃ F : Subgroup G, Finite F ∧
    ∃ q : F →* (Fin m → S), Function.Surjective q

private def coord {m : ℕ} {S : Type} [Group S] (i : Fin m) : (Fin m → S) →* S where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A finite-index subgroup inherits a finite subgroup with a quotient isomorphic to `S`. -/
theorem finite_index_simple_quotient {G S : Type} [Group G] [Group S]
    [IsSimpleGroup S] (powers : HasFinitePowerQuotients G S)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ (K : Type) (_ : Group K) (_ : Finite K),
      (∃ f : K →* H, Function.Injective f) ∧ ∃ q : K →* S, Function.Surjective q := by
  classical
  let N := H.normalCore
  let _ : N.Normal := H.normalCore_normal
  let _ : N.FiniteIndex := inferInstanceAs H.normalCore.FiniteIndex
  let _ := Fintype.ofFinite (G ⧸ N)
  let m := Fintype.card (G ⧸ N) + 1
  obtain ⟨F, finiteF, q, surj⟩ := powers m
  obtain ⟨a, ha⟩ := exists_ne (1 : S)
  let singleton (i : Fin m) : Fin m → S := fun j => if j = i then a else 1
  let lift (i : Fin m) : F := (surj (singleton i)).choose
  have hs (i : Fin m) : q (lift i) = singleton i := (surj (singleton i)).choose_spec
  obtain ⟨i, j, hij, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin m => (QuotientGroup.mk' N) ((lift i : F) : G)) (by simp [m])
  let K := N.comap F.subtype
  let _ : K.Normal := (inferInstance : N.Normal).comap F.subtype
  let _ : Finite F := finiteF
  let t := lift i / lift j
  have ht : t ∈ K := by
    change ((lift i : F) : G) / ((lift j : F) : G) ∈ N
    exact QuotientGroup.eq_iff_div_mem.mp eq
  let f := (coord i).comp q
  have hf : Function.Surjective f :=
    (show Function.Surjective (coord (S := S) i) from fun x => ⟨fun _ => x, rfl⟩).comp surj
  have hft : f t = a := by
    change q (lift i / lift j) i = a
    rw [map_div, hs, hs]
    simp [singleton, hij]
  have norm : (K.map f).Normal := (inferInstance : K.Normal).map f hf
  have top : K.map f = ⊤ := norm.eq_bot_or_eq_top.resolve_left fun bot => ha (by
    have hmem : a ∈ K.map f := ⟨t, ht, hft⟩
    rwa [bot, Subgroup.mem_bot] at hmem)
  let embed : K →* H :=
    (F.subtype.comp K.subtype).codRestrict H fun x => H.normalCore_le x.property
  refine ⟨K, inferInstance, inferInstance, ⟨embed, ?_⟩, f.comp K.subtype, ?_⟩
  · intro x y eq
    have heq : (x.val : G) = (y.val : G) := congrArg (fun z : H => (z : G)) eq
    exact Subtype.ext (Subtype.ext heq)
  · intro a
    have mem : a ∈ K.map f := by rw [top]; exact Subgroup.mem_top a
    obtain ⟨x, hx, he⟩ := mem
    exact ⟨⟨x, hx⟩, he⟩

/-- Cornulier's finite-power criterion rules out residual solvability in every finite-index subgroup. -/
theorem not_virtually_residual {G S : Type} [Group G] [Group S] [IsSimpleGroup S]
    [Group.IsPerfect S] (powers : HasFinitePowerQuotients G S)
    (H : Subgroup G) [H.FiniteIndex] : ¬ ResiduallySolvable H := by
  intro h
  obtain ⟨K, groupK, finiteK, ⟨f, hf⟩, q, hq⟩ := finite_index_simple_quotient powers H
  exact not_residual_of_simple_quotient q hq (residual_of_injective f hf h)

/-- Construct a finitely generated carrier for the finite-power criterion,
with a decidable word problem and computable separation by finite permutations.
Each representation is encoded by its degree and generator image lists. -/
def H1 : Prop :=
  ∃ (n : ℕ) (R : Set (FreeGroup (Fin n))) (S : Type) (_ : Group S) (_ : Finite S)
    (_ : IsSimpleGroup S) (_ : Group.IsPerfect S),
    (∀ m : ℕ, ∃ F : Subgroup (PresentedGroup R), Finite F ∧
      ∃ q : F →* (Fin m → S), Function.Surjective q) ∧
    let trivial := fun w : List (Fin n × Bool) => PresentedGroup.mk R (FreeGroup.mk w) = 1
    ComputablePred trivial ∧
    ∃ separate : List (Fin n × Bool) → ℕ × List (List ℕ), Computable separate ∧
      ∀ w, ¬ trivial w →
        ∃ (m : ℕ) (f : PresentedGroup R →* Equiv.Perm (Fin m)),
          f (PresentedGroup.mk R (FreeGroup.mk w)) ≠ 1 ∧
          separate w = (m, List.ofFn fun i : Fin n =>
            List.ofFn fun j : Fin m => (f (PresentedGroup.of (rels := R) i) j).val)

/-- Embed a finitely generated group with effective finite separation and a
solvable word problem into a finitely presented residually finite group. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Set (FreeGroup (Fin n))),
    let trivial := fun w : List (Fin n × Bool) => PresentedGroup.mk R (FreeGroup.mk w) = 1
    (ComputablePred trivial ∧
      ∃ separate : List (Fin n × Bool) → ℕ × List (List ℕ), Computable separate ∧
        ∀ w, ¬ trivial w →
          ∃ (m : ℕ) (f : PresentedGroup R →* Equiv.Perm (Fin m)),
            f (PresentedGroup.mk R (FreeGroup.mk w)) ≠ 1 ∧
            separate w = (m, List.ofFn fun i : Fin n =>
              List.ofFn fun j : Fin m => (f (PresentedGroup.of (rels := R) i) j).val)) →
    ∃ (m : ℕ) (T : Set (FreeGroup (Fin m))), T.Finite ∧
      ResiduallyFinite (PresentedGroup T) ∧
      ∃ f : PresentedGroup R →* PresentedGroup T, Function.Injective f

theorem main : H1 → H2 → type_of% @OMA.S_mo_491978.main := by
  rintro ⟨n, R, S, groupS, finiteS, simpleS, perfectS, powers, effective⟩ embed
  obtain ⟨m, T, finiteT, rf, f, hf⟩ := embed n R effective
  have powers' : HasFinitePowerQuotients (PresentedGroup T) S := by
    intro k
    obtain ⟨F, finiteF, q, hq⟩ := powers k
    let _ : Finite F := finiteF
    let e := F.equivMapOfInjective f hf
    exact ⟨F.map f, Finite.of_equiv F e.toEquiv, q.comp e.symm.toMonoidHom,
      hq.comp e.symm.surjective⟩
  exact ⟨m, T, finiteT, rf, fun H finiteIndex =>
    let _ : H.FiniteIndex := finiteIndex
    not_virtually_residual powers' H⟩

end OMA.R_mo_491978_R1
