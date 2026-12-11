import OMAStatements.S_mo_324430

/-!
The nth word tuple can be computed by enumerating all generator assignments to
permutation groups of degrees at most n. Evaluate the free generators in their
joint product and generate the resulting finite subgroup by repeated multiplication
and inversion. Enumerate its k-tuples and retain those generating a p-group in
each coordinate and agreeing with the original generators in every p-coordinate.
The latter coordinates are identified by testing whether their original image
orders are powers of p. Minimize the mixed-radix table key among these tuples,
then enumerate signed word tuples by code until one realizes that key.
-/

namespace OMA.MO324430

open OMA.S_mo_324430

private abbrev SmallTest (k n : ℕ) := (m : Fin (n + 1)) × (Fin k → Equiv.Perm (Fin m.val))

private def test {k n : ℕ} (j : SmallTest k n) : Test k := ⟨j.1.val, j.2⟩

private abbrev Stage (k n : ℕ) := (j : SmallTest k n) → PermAt (test j)

private def stageEval (k n : ℕ) : Word k →* Stage k n :=
  MonoidHom.pi fun j => eval (test j)

private def admissible {k : ℕ} (p n : ℕ) (w : Fin k → Word k) : Prop :=
  (∀ j : Test k, j.1 ≤ n → IsPGroup p (FreeGroup.lift (fun i => eval j (w i))).range) ∧
  (∀ j : PTest k p, j.val.1 ≤ n → ∀ i, eval j.val (w i) = j.val.2 i)

private theorem admissible_mono {k p m n : ℕ} {w : Fin k → Word k}
    (hmn : m ≤ n) (hw : admissible p n w) : admissible p m w :=
  ⟨fun j hj => hw.1 j (hj.trans hmn), fun j hj => hw.2 j (hj.trans hmn)⟩

private theorem pi_pGroup {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Group (A i)] {p : ℕ} (h : ∀ i, IsPGroup p (A i)) :
    IsPGroup p (∀ i, A i) := by
  classical
  rw [isPGroup_iff_pow_pow_eq_one]
  intro x
  choose e he using fun i => (isPGroup_iff_pow_pow_eq_one.mp (h i)) (x i)
  refine ⟨Finset.univ.sup e, funext fun i => ?_⟩
  change x i ^ p ^ (Finset.univ.sup e) = 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := e) (Finset.mem_univ i))
  rw [hd, pow_add, pow_mul, he i, one_pow]

private theorem admissible_exists (k p n : ℕ) [Fact p.Prime] :
    ∃ w : Fin k → Word k, admissible p n w := by
  classical
  let E := stageEval k n
  let I := {j : SmallTest k n // IsPGroup p (eval (test j)).range}
  let _ : Fintype I := Fintype.ofFinite I
  let B := (j : I) → (eval (test j.val)).range
  have hB : IsPGroup p B := pi_pGroup fun j : I => j.property
  let f : E.range →* B := MonoidHom.pi fun j => {
    toFun := fun x => ⟨x.val j.val, by
      obtain ⟨u, hu⟩ := x.property
      exact ⟨u, congrFun hu j.val⟩⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  let f' := f.rangeRestrict
  let Q : Sylow p E.range := default
  let Q' := Q.mapSurjective f.rangeRestrict_surjective
  have hQtop : Q'.toSubgroup = ⊤ := by
    exact (Q'.is_maximal' ((hB.to_subgroup f.range).to_subgroup ⊤) le_top).symm
  have lifts (i : Fin k) : ∃ q : Q.toSubgroup, f q.val = f (E.rangeRestrict (FreeGroup.of i)) := by
    have hm : f' (E.rangeRestrict (FreeGroup.of i)) ∈ Q'.toSubgroup := by rw [hQtop]; trivial
    obtain ⟨q, hq, heq⟩ := hm
    exact ⟨⟨q, hq⟩, congrArg Subtype.val heq⟩
  choose q hq using lifts
  have fromWord (i : Fin k) : ∃ w : Word k, E w = (q i).val.val := (q i).val.property
  choose w hw using fromWord
  refine ⟨w, ?_, ?_⟩
  · intro j hj
    let j' : SmallTest k n := ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, j.2⟩
    let coord : E.range →* PermAt j := (Pi.evalMonoidHom (fun t => PermAt (test t)) j').comp E.range.subtype
    apply (Q.isPGroup'.map coord).to_le
    apply FreeGroup.range_lift_le
    rintro _ ⟨i, rfl⟩
    exact ⟨(q i).val, (q i).property, (congrFun (hw i) j').symm⟩
  · intro j hj i
    let j' : I := ⟨⟨⟨j.val.1, Nat.lt_succ_of_le hj⟩, j.val.2⟩, j.property⟩
    have h₁ := congrFun (hw i) j'.val
    have h₂ := congrArg Subtype.val (congrFun (hq i) j')
    exact h₁.trans (h₂.trans FreeGroup.lift_apply_of)

private abbrev Layer (k n : ℕ) :=
  Fin k → (Fin k → Equiv.Perm (Fin n)) → Equiv.Perm (Fin n)

private def observe {k : ℕ} (n : ℕ) (w : Fin k → Word k) : Layer k n :=
  fun i a => eval ⟨n, a⟩ (w i)

private def permCode {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ :=
  Encodable.encode (List.ofFn fun i : Fin n => (g i).val)

private theorem permCode_injective (n : ℕ) :
    Function.Injective (@permCode n) := by
  intro g h he
  have hl := Encodable.encode_injective he
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hi := congrArg (fun l : List ℕ => l[i.val]?) hl
  simpa using hi

private def assignmentCode {k n : ℕ} (a : Fin k → Equiv.Perm (Fin n)) : ℕ :=
  Encodable.encode (List.ofFn fun i : Fin k => permCode (a i))

private theorem assignmentCode_injective (k n : ℕ) :
    Function.Injective (@assignmentCode k n) := by
  intro a b he
  have hl := Encodable.encode_injective he
  funext i
  apply permCode_injective n
  have hi := congrArg (fun l : List ℕ => l[i.val]?) hl
  simpa using hi

private def assignments (k n : ℕ) : List (Fin k → Equiv.Perm (Fin n)) :=
  let _ : LinearOrder (Fin k → Equiv.Perm (Fin n)) :=
    LinearOrder.lift' assignmentCode (assignmentCode_injective k n)
  Finset.univ.sort (· ≤ ·)

private theorem mem_assignments {k n : ℕ} (a : Fin k → Equiv.Perm (Fin n)) :
    a ∈ assignments k n := by
  simp [assignments]

/-- Encode a finite table using the numerical codes of its permutations and assignments. -/
private def tableCode {k n : ℕ} (t : Layer k n) : ℕ :=
  Encodable.encode (List.ofFn fun i : Fin k =>
    (assignments k n).map fun a => permCode (t i a))

private theorem tableCode_injective (k n : ℕ) :
    Function.Injective (@tableCode k n) := by
  intro a b he
  have hl := Encodable.encode_injective he
  funext i f
  apply permCode_injective n
  have hi := congrArg (fun l : List (List ℕ) => l[i.val]?) hl
  have heq : (assignments k n).map (fun g => permCode (a i g)) =
      (assignments k n).map (fun g => permCode (b i g)) := by
    simpa using hi
  exact List.map_inj_left.mp heq f (mem_assignments f)

private def digit {k : ℕ} (n : ℕ) (w : Fin k → Word k) : ℕ :=
  tableCode (observe n w)

private def radix (k n : ℕ) : ℕ := Finset.univ.sup (@tableCode k n) + 1

private theorem digit_lt {k : ℕ} (n : ℕ) (w : Fin k → Word k) :
    digit n w < radix k n :=
  Nat.lt_succ_of_le (Finset.le_sup (f := @tableCode k n) (Finset.mem_univ (observe n w)))

/-- The earlier layers are the more significant digits of this mixed-radix key. -/
private def key {k : ℕ} (w : Fin k → Word k) : ℕ → ℕ
  | 0 => digit 0 w
  | n + 1 => key w n * radix k (n + 1) + digit (n + 1) w

private theorem key_div {k : ℕ} (w : Fin k → Word k) (n : ℕ) :
    key w (n + 1) / radix k (n + 1) = key w n := by
  have hb : 0 < radix k (n + 1) := Nat.succ_pos _
  rw [key, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (digit_lt _ _), add_zero]

private theorem lower_key {k m n : ℕ} {u w : Fin k → Word k}
    (hmn : m ≤ n) (h : key u n ≤ key w n) : key u m ≤ key w m := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero hmn] using h
  | succ n ih =>
    by_cases he : m = n + 1
    · simpa [he] using h
    · apply ih (by omega)
      simpa only [key_div] using Nat.div_le_div_right (c := radix k (n + 1)) h

private theorem key_bound {k : ℕ} (w : Fin k → Word k) (n : ℕ) :
    key w n < ∏ j ∈ Finset.range (n + 1), radix k j := by
  induction n with
  | zero => simpa [key] using digit_lt 0 w
  | succ n ih =>
    rw [key, Finset.prod_range_succ]
    have h₁ := digit_lt (n + 1) w
    have h₂ := Nat.mul_le_mul_right (radix k (n + 1)) (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at h₂
    omega

private theorem observe_of_key_eq {k : ℕ} {u w : Fin k → Word k} {n : ℕ}
    (h : key u n = key w n) : observe n u = observe n w := by
  suffices hd : digit n u = digit n w by
    exact tableCode_injective k n hd
  cases n with
  | zero => exact h
  | succ n =>
    have h' := congrArg (fun x => x % radix k (n + 1)) h
    simpa [key, Nat.add_mod, Nat.mod_eq_of_lt (digit_lt (n + 1) u),
      Nat.mod_eq_of_lt (digit_lt (n + 1) w)] using h'

/-- Decode a tuple of signed words, using the empty word for a missing entry. -/
private def wordCode (k c : ℕ) (i : Fin k) : Word k :=
  FreeGroup.mk (((Encodable.decode (α := List (List (Fin k × Bool))) c).getD []).getD i.val [])

private theorem wordCode_surjective (k : ℕ) : Function.Surjective (wordCode k) := by
  classical
  intro w
  have hw (i : Fin k) : ∃ l : List (Fin k × Bool), FreeGroup.mk l = w i := by
    obtain ⟨a⟩ := w i
    exact ⟨a, rfl⟩
  choose l hl using hw
  refine ⟨Encodable.encode (List.ofFn l), funext fun i => ?_⟩
  simp [wordCode, hl]

private theorem some_key (k p n : ℕ) [Fact p.Prime] :
    ∃ a, ∃ w : Fin k → Word k, admissible p n w ∧ key w n = a := by
  obtain ⟨w, hw⟩ := admissible_exists k p n
  exact ⟨key w n, w, hw, rfl⟩

private noncomputable def minKey (k p n : ℕ) [Fact p.Prime] : ℕ := by
  classical
  exact Nat.find (some_key k p n)

private theorem some_code (k p n : ℕ) [Fact p.Prime] :
    ∃ c, admissible p n (wordCode k c) ∧ key (wordCode k c) n = minKey k p n := by
  classical
  obtain ⟨w, hw⟩ := Nat.find_spec (some_key k p n)
  obtain ⟨c, rfl⟩ := wordCode_surjective k w
  exact ⟨c, hw⟩

/-- At stage n, take the first tuple of words attaining the least admissible key. -/
private noncomputable def words (k p n : ℕ) [Fact p.Prime] : Fin k → Word k := by
  classical
  exact wordCode k (Nat.find (some_code k p n))

private theorem words_spec (k p n : ℕ) [Fact p.Prime] :
    admissible p n (words k p n) ∧
      ∀ w : Fin k → Word k, admissible p n w → key (words k p n) n ≤ key w n := by
  classical
  obtain ⟨hw, hkey⟩ := Nat.find_spec (some_code k p n)
  refine ⟨hw, fun w h => ?_⟩
  change key (wordCode k (Nat.find (some_code k p n))) n ≤ _
  rw [hkey]
  exact Nat.find_min' (some_key k p n) ⟨w, h, rfl⟩

private theorem stabilize (k p m : ℕ) [Fact p.Prime] :
    ∃ N ≥ m, ∀ n ≥ N, observe m (words k p n) = observe m (words k p N) := by
  classical
  let f := fun t => key (words k p (m + t)) m
  have hf : Monotone f := by
    intro a b hab
    have hmn : m + a ≤ m + b := Nat.add_le_add_left hab m
    exact lower_key (Nat.le_add_right m a) ((words_spec k p (m + a)).2 _
      (admissible_mono hmn (words_spec k p (m + b)).1))
  let b := ∏ j ∈ Finset.range (m + 1), radix k j
  let S := (Finset.range b).filter fun v => v ∈ Set.range f
  have hm (t : ℕ) : f t ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (key_bound _ m), ⟨t, rfl⟩⟩
  have hne : S.Nonempty := ⟨f 0, hm 0⟩
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  refine ⟨m + t, Nat.le_add_right _ _, fun n hn => ?_⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right m t) hn)
  apply observe_of_key_eq
  change f a = f t
  have ha : f a ≤ S.max' hne := Finset.le_max' S _ (hm a)
  rw [← ht] at ha
  exact le_antisymm ha (hf (by omega))


private theorem mem_finiteClosure {I G : Type} {A : I → Type} [Group G] [∀ j, Group (A j)]
    {f : G →* ∀ j, A j} {x : ∀ j, A j} :
    x ∈ finiteClosure f ↔ ∀ s : Finset I, ∃ u : G, ∀ j ∈ s, f u j = x j :=
  Iff.rfl

private noncomputable def stageLimit (k p : ℕ) [Fact p.Prime] (i : Fin k) (j : Test k) :
    PermAt j :=
  observe j.1 (words k p (stabilize k p j.1).choose) i j.2

private theorem limit_at (k p : ℕ) [Fact p.Prime] (j : Test k) :
    ∃ N ≥ j.1, ∀ n ≥ N, ∀ i, eval j (words k p n i) = stageLimit k p i j := by
  obtain ⟨hle, heq⟩ := (stabilize k p j.1).choose_spec
  refine ⟨(stabilize k p j.1).choose, hle, fun n hn i => ?_⟩
  exact congrFun (congrFun (heq n hn) i) j.2

private def wordAt {k : ℕ} (v : Fin k → AllValues k) (j : Test k) : Word k →* PermAt j :=
  FreeGroup.lift fun i => v i j

private theorem wordAt_apply {k : ℕ} (v : Fin k → AllValues k) (j : Test k) (u : Word k) :
    wordAt v j u = FreeGroup.lift v u j := by
  let πj : AllValues k →* PermAt j := Pi.evalMonoidHom PermAt j
  have h : wordAt v j = πj.comp (FreeGroup.lift v) := by
    ext i : 1
    simp [wordAt, πj]
  exact DFunLike.congr_fun h u

private theorem generated_in_completion (k p : ℕ) [Fact p.Prime] :
    Generated (stageLimit k p) ≤ Completion k := by
  classical
  intro g hg
  apply mem_finiteClosure.mpr
  intro s
  obtain ⟨u, hu⟩ := mem_finiteClosure.mp hg s
  let N := s.sup fun j => (limit_at k p j).choose
  refine ⟨FreeGroup.lift (words k p N) u, fun j hj => ?_⟩
  have hN : (limit_at k p j).choose ≤ N := Finset.le_sup (f := fun j => (limit_at k p j).choose) hj
  have hv := (limit_at k p j).choose_spec.2 N hN
  have h : (eval j).comp (FreeGroup.lift (words k p N)) = wordAt (stageLimit k p) j := by
    ext i : 1
    simpa [wordAt] using hv i
  exact (DFunLike.congr_fun h u).trans ((wordAt_apply _ _ _).trans (hu j hj))

private noncomputable def finiteIndexEquiv (G : Type) [Finite G] :
    G ≃ Fin (Nat.card G) := Finite.equivFin G

/-- The regular representation on a numbered finite set. -/
private noncomputable def cayley (G : Type) [Group G] [Finite G] :
    G →* Equiv.Perm (Fin (Nat.card G)) where
  toFun g := (finiteIndexEquiv G).symm.trans ((Equiv.mulLeft g).trans (finiteIndexEquiv G))
  map_one' := by
    apply Equiv.ext
    intro x
    change finiteIndexEquiv G (1 * (finiteIndexEquiv G).symm x) = x
    simp
  map_mul' a b := by
    apply Equiv.ext
    intro x
    let e := finiteIndexEquiv G
    change e ((a * b) * e.symm x) = e (a * e.symm (e (b * e.symm x)))
    simp [mul_assoc]

private noncomputable def decodeCayley {G : Type} [Group G] [Finite G]
    (σ : Equiv.Perm (Fin (Nat.card G))) : G :=
  (finiteIndexEquiv G).symm (σ ((finiteIndexEquiv G) 1))

private theorem decode_cayley {G : Type} [Group G] [Finite G] (g : G) :
    decodeCayley (cayley G g) = g := by
  let e := finiteIndexEquiv G
  change e.symm (e (g * e.symm (e 1))) = g
  simp

private noncomputable def comparison {k : ℕ} (v : Fin k → AllValues k) (j : Test k) :
    Test k :=
  ⟨Nat.card (wordAt v j).range,
    fun i => cayley (wordAt v j).range ((wordAt v j).rangeRestrict (FreeGroup.of i))⟩

private theorem comparison_eval {k : ℕ} (v : Fin k → AllValues k) (j : Test k) :
    eval (comparison v j) = (cayley (wordAt v j).range).comp (wordAt v j).rangeRestrict := by
  ext i : 1
  change FreeGroup.lift (fun a : Fin k =>
    cayley (wordAt v j).range ((wordAt v j).rangeRestrict (FreeGroup.of a))) (FreeGroup.of i) = _
  exact FreeGroup.lift_apply_of

private noncomputable def comparisonP {k p : ℕ} (v : Fin k → AllValues k)
    (hv : ∀ j : Test k, IsPGroup p (wordAt v j).range) (j : Test k) : PTest k p :=
  ⟨comparison v j, by
    have hh : IsPGroup p ((cayley (wordAt v j).range).comp (wordAt v j).rangeRestrict).range := by
      rw [← MonoidHom.map_range]
      exact ((hv j).to_subgroup _).map _
    exact (comparison_eval v j).symm ▸ hh⟩

private noncomputable def recoverValues {k p : ℕ} (v : Fin k → AllValues k)
    (hv : ∀ j : Test k, IsPGroup p (wordAt v j).range) (x : PCompletion k p) :
    AllValues k :=
  fun j => (decodeCayley (G := (wordAt v j).range) (x.val (comparisonP v hv j))).val

private theorem recover_at {k p : ℕ} {v : Fin k → AllValues k}
    {hv : ∀ j : Test k, IsPGroup p (wordAt v j).range}
    {x : PCompletion k p} {j : Test k} {u : Word k}
    (h : pEval k p u (comparisonP v hv j) = x.val (comparisonP v hv j)) :
    recoverValues v hv x j = FreeGroup.lift v u j := by
  have hh : cayley (wordAt v j).range ((wordAt v j).rangeRestrict u) =
      x.val (comparisonP v hv j) :=
    (DFunLike.congr_fun (comparison_eval v j).symm u).trans h
  change (decodeCayley (G := (wordAt v j).range) (x.val (comparisonP v hv j))).val = _
  rw [← hh, decode_cayley]
  exact wordAt_apply v j u

private theorem recover_mem {k p : ℕ} (v : Fin k → AllValues k)
    (hv : ∀ j : Test k, IsPGroup p (wordAt v j).range) (x : PCompletion k p) :
    recoverValues v hv x ∈ Generated v := by
  classical
  apply mem_finiteClosure.mpr
  intro s
  obtain ⟨u, hu⟩ := mem_finiteClosure.mp x.property (s.image (comparisonP v hv))
  exact ⟨u, fun j hj => (recover_at (hu _ (Finset.mem_image_of_mem _ hj))).symm⟩

private noncomputable def splitting {k p : ℕ} (v : Fin k → AllValues k)
    (hv : ∀ j : Test k, IsPGroup p (wordAt v j).range) : PCompletion k p →* Generated v where
  toFun x := ⟨recoverValues v hv x, recover_mem v hv x⟩
  map_one' := by
    classical
    apply Subtype.ext
    funext j
    have h := @recover_at k p v hv 1 j 1 (by simp)
    simpa using h
  map_mul' x y := by
    classical
    apply Subtype.ext
    funext j
    let q := comparisonP v hv j
    obtain ⟨u, hu⟩ := mem_finiteClosure.mp x.property {q}
    obtain ⟨w, hw⟩ := mem_finiteClosure.mp y.property {q}
    have hu' := hu q (Finset.mem_singleton_self q)
    have hw' := hw q (Finset.mem_singleton_self q)
    have huw : pEval k p (u * w) q = (x * y).val q := by
      rw [map_mul]
      exact congrArg₂ (· * ·) hu' hw'
    change recoverValues v hv (x * y) j = recoverValues v hv x j * recoverValues v hv y j
    rw [recover_at huw, recover_at hu', recover_at hw', map_mul]
    rfl

private theorem p_agreement {k p : ℕ} (v : Fin k → AllValues k)
    (h : ∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i)) :
    (restrictP k p).comp (FreeGroup.lift v) = pEval k p := by
  ext i : 1
  simpa using h i

private theorem splitting_right {k p : ℕ} (v : Fin k → AllValues k)
    (hv : ∀ j : Test k, IsPGroup p (wordAt v j).range)
    (h : ∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i))
    (x : PCompletion k p) (j : PTest k p) : (splitting v hv x).val j.val = x.val j := by
  classical
  let q := comparisonP v hv j.val
  obtain ⟨u, hu⟩ := mem_finiteClosure.mp x.property {q, j}
  change recoverValues v hv x j.val = x.val j
  rw [recover_at (hu q (by simp))]
  exact (congrFun (DFunLike.congr_fun (p_agreement v h) u) j).trans (hu j (by simp))

private theorem splitting_surjective {k p : ℕ} (v : Fin k → AllValues k)
    (hv : ∀ j : Test k, IsPGroup p (wordAt v j).range)
    (h : ∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i)) :
    Function.Surjective (splitting v hv) := by
  classical
  intro g
  have hg : restrictP k p g.val ∈ PCompletion k p := by
    apply mem_finiteClosure.mpr
    intro s
    obtain ⟨u, hu⟩ := mem_finiteClosure.mp g.property (s.image Subtype.val)
    refine ⟨u, fun j hj => ?_⟩
    exact (congrFun (DFunLike.congr_fun (p_agreement v h) u) j).symm.trans
      (hu j.val (Finset.mem_image_of_mem _ hj))
  let x : PCompletion k p := ⟨restrictP k p g.val, hg⟩
  refine ⟨x, Subtype.ext (funext fun j => ?_)⟩
  let q := comparisonP v hv j
  obtain ⟨u, hu⟩ := mem_finiteClosure.mp g.property {q.val, j}
  have hq : pEval k p u q = x.val q :=
    (congrFun (DFunLike.congr_fun (p_agreement v h) u) q).symm.trans (hu q.val (by simp))
  exact (recover_at hq).trans (hu j (by simp))

end OMA.MO324430

open OMA.S_mo_324430 OMA.MO324430

theorem OMA.solution : type_of% @OMA.S_mo_324430.main := by
  intro k p hp
  let _ : Fact p.Prime := ⟨hp⟩
  let v := stageLimit k p
  have hv (j : Test k) : IsPGroup p (wordAt v j).range := by
    obtain ⟨N, hN, hEq⟩ := limit_at k p j
    have h : wordAt v j = FreeGroup.lift (fun i => eval j (words k p N i)) := by
      ext i : 1
      simpa [wordAt] using (hEq N le_rfl i).symm
    rw [h]
    exact (words_spec k p N).1.1 j hN
  have hpv (i : Fin k) : restrictP k p (v i) = pEval k p (FreeGroup.of i) := by
    funext j
    obtain ⟨N, hN, hEq⟩ := limit_at k p j.val
    change v i j.val = eval j.val (FreeGroup.of i)
    simpa [eval] using (hEq N le_rfl i).symm.trans ((words_spec k p N).1.2 j hN i)
  refine ⟨fun n => words k p n, v, fun j => ?_, hv, hpv, generated_in_completion k p,
    splitting v hv, splitting_right v hv hpv, splitting_surjective v hv hpv, ?_⟩
  · obtain ⟨N, _, hN⟩ := limit_at k p j
    exact ⟨N, hN⟩
  · intro j
    refine ⟨comparisonP v hv j, fun x y he => ?_⟩
    change recoverValues v hv x j = recoverValues v hv y j
    simp only [recoverValues, he]
