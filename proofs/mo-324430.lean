import OMAStatements.S_mo_324430
import Mathlib

-- Problem: mo-324430
-- Upstream: https://mathoverflow.net/questions/324430
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_324430

open OMA.S_mo_324430
open Filter

theorem finitePi {I : Type*} [Finite I] {A : I → Type*} [∀ i, Group (A i)]
    {p : ℕ} (h : ∀ i, IsPGroup p (A i)) : IsPGroup p (∀ i, A i) := by
  classical
  intro x
  choose e he using fun i => h i (x i)
  let := Fintype.ofFinite I
  refine ⟨Finset.univ.sum e, ?_⟩
  funext i
  change x i ^ p ^ (Finset.univ.sum e) = 1
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (he i)).trans (pow_dvd_pow p (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))))

theorem finiteApprox (k p : ℕ) [Fact p.Prime] (t : Finset (Test k)) :
    ∃ w : Fin k → Word k, ∀ j ∈ t,
      IsPGroup p (FreeGroup.lift (fun i => eval j (w i))).range ∧
      (IsPGroup p (eval j).range → ∀ i, eval j (w i) = eval j (FreeGroup.of i)) := by
  classical
  let f : Word k →* ((j : t) → PermAt j.val) := MonoidHom.pi fun j => eval j.val
  let J := {j : t // IsPGroup p (eval j.val).range}
  let g : f.range →* ((j : J) → (eval j.val.val).range) :=
    MonoidHom.pi fun j =>
      { toFun := fun x => ⟨x.val j.val, by
          obtain ⟨u, hu⟩ := x.property
          exact ⟨u, congrFun hu j.val⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have hg : IsPGroup p g.range :=
    (finitePi fun j : J => j.property).to_subgroup g.range
  let S : Sylow p f.range := Sylow.nonempty.some
  have htop : (S.mapSurjective g.rangeRestrict_surjective : Subgroup g.range) = ⊤ :=
    ((S.mapSurjective g.rangeRestrict_surjective).is_maximal' (hg.to_subgroup ⊤) le_top).symm
  have hLift : ∀ i : Fin k, ∃ x : f.range, x ∈ S ∧
      g.rangeRestrict x = g.rangeRestrict (f.rangeRestrict (FreeGroup.of i)) := by
    intro i
    have hm : g.rangeRestrict (f.rangeRestrict (FreeGroup.of i)) ∈
        (S.mapSurjective g.rangeRestrict_surjective : Subgroup g.range) := by
      rw [htop]
      trivial
    exact hm
  choose x hxS hxg using hLift
  choose w hw using fun i => f.rangeRestrict_surjective (x i)
  refine ⟨w, ?_⟩
  intro j hj
  let e : f.range →* PermAt j := (Pi.evalMonoidHom (fun j : t => PermAt j.val) ⟨j, hj⟩).comp f.range.subtype
  have hmem : ∀ i, eval j (w i) = e (x i) := by
    intro i
    exact congrArg (fun z : f.range => z.val ⟨j, hj⟩) (hw i)
  constructor
  · have hle : (FreeGroup.lift (fun i => eval j (w i))).range ≤ (S : Subgroup f.range).map e := by
      apply FreeGroup.range_lift_le
      rintro _ ⟨i, rfl⟩
      exact ⟨x i, hxS i, (hmem i).symm⟩
    exact (S.isPGroup'.map e).of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  · intro hp i
    have h := congrArg (fun z : g.range => (z.val ⟨⟨j, hj⟩, hp⟩).val) (hxg i)
    exact (hmem i).trans h


theorem limitApprox (k p : ℕ) [Fact p.Prime] :
    ∃ (words : ℕ → Fin k → Word k) (v : Fin k → AllValues k),
      (∀ j : Test k, ∃ N, ∀ n ≥ N, ∀ i, eval j (words n i) = v i j) ∧
      (∀ j : Test k, IsPGroup p (FreeGroup.lift (fun i => v i j)).range) ∧
      (∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i)) := by
  classical
  have : Nonempty (Test k) := ⟨⟨0, fun _ => 1⟩⟩
  obtain ⟨a, ha⟩ := exists_surjective_nat (Test k)
  let t : ℕ → Finset (Test k) := fun n => (Finset.range (n+1)).image a
  choose w hw using fun n => finiteApprox k p (t n)
  let : ∀ j : Test k, TopologicalSpace (PermAt j) := fun _ => ⊥
  have : ∀ j : Test k, DiscreteTopology (PermAt j) := fun j => discreteTopology_bot _
  let u : ℕ → (Fin k → AllValues k) := fun n i j => eval j (w n i)
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq u
  have hconv : ∀ j : Test k, ∃ N, ∀ n ≥ N, ∀ i, eval j (w (φ n) i) = v i j := by
    intro j
    have he : ∀ i : Fin k, ∀ᶠ n in atTop, eval j (w (φ n) i) = v i j := by
      intro i
      have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv i) j
      rw [nhds_discrete] at h
      exact tendsto_pure.mp h
    exact eventually_atTop.mp (Filter.eventually_all.mpr he)
  refine ⟨w ∘ φ, v, hconv, ?_, ?_⟩
  · intro j
    obtain ⟨m, rfl⟩ := ha j
    obtain ⟨N, hN⟩ := hconv (a m)
    let n := max m N
    have hm : a m ∈ t (φ n) := Finset.mem_image.mpr
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left m N).trans hφ.le_apply)), rfl⟩
    have he : (fun i => eval (a m) (w (φ n) i)) = (fun i => v i (a m)) :=
      funext (hN n (le_max_right m N))
    rw [← he]
    exact (hw (φ n) (a m) hm).1
  · intro i
    funext j
    obtain ⟨m, hm⟩ := ha j.val
    obtain ⟨N, hN⟩ := hconv j.val
    let n := max m N
    have hmem : j.val ∈ t (φ n) := Finset.mem_image.mpr
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left m N).trans hφ.le_apply)), hm⟩
    exact (hN n (le_max_right m N) i).symm.trans ((hw (φ n) j.val hmem).2 j.property i)


theorem liftMap {I G H : Type*} [Group G] [Group H] (f : G →* H) (v : I → G)
    (u : FreeGroup I) : f (FreeGroup.lift v u) = FreeGroup.lift (fun i => f (v i)) u := by
  have h : f.comp (FreeGroup.lift v) = FreeGroup.lift (fun i => f (v i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact DFunLike.congr_fun h u

theorem liftAt {k : ℕ} (v : Fin k → AllValues k) (j : Test k) (u : Word k) :
    FreeGroup.lift v u j = FreeGroup.lift (fun i => v i j) u :=
  liftMap (Pi.evalMonoidHom PermAt j) v u

theorem generatedLe {k : ℕ} {words : ℕ → Fin k → Word k} {v : Fin k → AllValues k}
    (h : ∀ j : Test k, ∃ N, ∀ n ≥ N, ∀ i, eval j (words n i) = v i j) :
    Generated v ≤ Completion k := by
  classical
  intro x hx t
  obtain ⟨u, hu⟩ := hx t
  have he : ∀ᶠ n in atTop, ∀ j ∈ t, ∀ i, eval j (words n i) = v i j :=
    (eventually_all_finset t).mpr (fun j _ => eventually_atTop.mpr (h j))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨FreeGroup.lift (words N) u, ?_⟩
  intro j hj
  change eval j (FreeGroup.lift (words N) u) = x j
  rw [liftMap, show (fun i => eval j (words N i)) = (fun i => v i j) from funext (hN N le_rfl j hj),
    ← liftAt]
  exact hu j hj

theorem splitting {k p : ℕ} (v : Fin k → AllValues k)
    (hp : ∀ j : Test k, IsPGroup p (FreeGroup.lift (fun i => v i j)).range)
    (hv : ∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i)) :
      ∃ s : PCompletion k p →* Generated v,
        (∀ x (j : PTest k p), (s x).val j.val = x.val j) ∧
        Function.Surjective s ∧
        (∀ j : Test k, ∃ q : PTest k p, ∀ x y : PCompletion k p,
          x.val q = y.val q → (s x).val j = (s y).val j) := by
  classical
  let q : Test k → PTest k p := fun j => ⟨⟨j.1, fun i => v i j⟩, hp j⟩
  have hvj : ∀ (j : PTest k p) (i : Fin k), v i j.val = j.val.2 i := by
    intro j i
    have h := congrFun (hv i) j
    change v i j.val = eval j.val (FreeGroup.of i) at h
    simpa [eval] using h
  have hq : ∀ j : PTest k p, q j.val = j := by
    rintro ⟨⟨m, a⟩, ha⟩
    apply Subtype.ext
    change (⟨m, fun i => v i ⟨m, a⟩⟩ : Test k) = ⟨m, a⟩
    exact congrArg (Sigma.mk m) (funext (hvj ⟨⟨m, a⟩, ha⟩))
  have hEval : ∀ (j : Test k) (u : Word k), eval (q j).val u = FreeGroup.lift v u j := by
    intro j u
    exact (liftAt v j u).symm
  have hEvalP : ∀ (j : PTest k p) (u : Word k), pEval k p u j = FreeGroup.lift v u j.val := by
    intro j u
    change FreeGroup.lift j.val.2 u = FreeGroup.lift v u j.val
    rw [liftAt, show (fun i => v i j.val) = j.val.2 from funext (hvj j)]
  let s : PCompletion k p →* Generated v :=
    { toFun := fun x => ⟨fun j => x.val (q j), by
        intro t
        obtain ⟨u, hu⟩ := x.property (t.image q)
        refine ⟨u, fun j hj => ?_⟩
        exact (hEval j u).symm.trans (hu (q j) (Finset.mem_image_of_mem q hj))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x j
    change x.val (q j.val) = x.val j
    exact eq_of_heq (congr_arg_heq x.val (hq j))
  · intro y
    let x : PCompletion k p := ⟨restrictP k p y.val, by
      intro t
      obtain ⟨u, hu⟩ := y.property (t.image Subtype.val)
      refine ⟨u, fun j hj => ?_⟩
      exact (hEvalP j u).trans (hu j.val (Finset.mem_image_of_mem Subtype.val hj))⟩
    refine ⟨x, Subtype.ext (funext fun j => ?_)⟩
    change y.val (q j).val = y.val j
    obtain ⟨u, hu⟩ := y.property {j, (q j).val}
    have h₁ := hu j (by simp)
    have h₂ := hu (q j).val (by simp)
    exact h₂.symm.trans ((hEvalP (q j) u).symm.trans ((hEval j u).trans h₁))
  · intro j
    exact ⟨q j, fun _ _ h => h⟩

end OMA.Aux_mo_324430

theorem OMA.solution : type_of% @OMA.S_mo_324430.main := by
  intro k p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨words, v, hw, hP, hv⟩ := OMA.Aux_mo_324430.limitApprox k p
  exact ⟨words, v, hw, hP, hv, OMA.Aux_mo_324430.generatedLe hw, OMA.Aux_mo_324430.splitting v hP hv⟩
