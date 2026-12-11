import OMAStatements.S_mo_324430

open OMA.S_mo_324430
open Filter

namespace OMA.P_mo_324430

lemma subseq {I : Type} [Countable I] {A : I → Type} [∀ j, Finite (A j)]
    (f : ℕ → ∀ j, A j) :
    ∃ (a : ∀ j, A j) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ j, ∀ᶠ n in atTop, f (φ n) j = a j := by
  letI : ∀ j, TopologicalSpace (A j) := fun _ => ⊥
  letI : ∀ j, DiscreteTopology (A j) := fun _ => ⟨rfl⟩
  obtain ⟨a, φ, hm, h⟩ := CompactSpace.tendsto_subseq f
  refine ⟨a, φ, hm, fun j => ?_⟩
  have hj := tendsto_pi_nhds.mp h j
  rw [nhds_discrete, tendsto_pure] at hj
  exact hj

lemma pPi {I : Type} [Fintype I] {A : I → Type} [∀ j, Group (A j)] {p : ℕ}
    (h : ∀ j, IsPGroup p (A j)) : IsPGroup p ((j : I) → A j) := by
  classical
  intro g
  choose e he using fun j => h j (g j)
  refine ⟨Finset.univ.sup e, ?_⟩
  funext j
  change g j ^ p ^ Finset.univ.sup e = 1
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_iff_pow_eq_one.mpr (he j)).trans
    (Nat.pow_dvd_pow p (Finset.le_sup (Finset.mem_univ j)))

lemma finiteApprox {k p : ℕ} [Fact p.Prime] (s : Finset (Test k)) :
    ∃ w : Fin k → Word k,
      (∀ j ∈ s, IsPGroup p (eval j).range → ∀ i, eval j (w i) = eval j (FreeGroup.of i)) ∧
      (∀ j ∈ s, IsPGroup p (FreeGroup.lift (fun i => eval j (w i))).range) := by
  classical
  let f : Word k →* ((j : s) → PermAt j.val) := MonoidHom.pi fun j => eval j.val
  let J := {j : s // IsPGroup p (eval j.val).range}
  let π : f.range →* ((j : J) → (eval j.val.val).range) := MonoidHom.pi fun j =>
    (Pi.evalMonoidHom _ j.val |>.comp f.range.subtype).codRestrict _ (by
      rintro ⟨_, u, rfl⟩
      exact ⟨u, rfl⟩)
  have hπ := pPi (fun j : J => j.property)
  let S : Sylow p f.range := Classical.choice Sylow.nonempty
  let T := S.mapSurjective π.rangeRestrict_surjective
  have hT : (T : Subgroup π.range) = ⊤ :=
    (T.is_maximal' (hπ.to_subgroup π.range |>.to_subgroup ⊤) le_top).symm
  have hw (i : Fin k) : ∃ u : Word k, f.rangeRestrict u ∈ S ∧
      π (f.rangeRestrict u) = π (f.rangeRestrict (FreeGroup.of i)) := by
    have hmem : π.rangeRestrict (f.rangeRestrict (FreeGroup.of i)) ∈
        (S : Subgroup f.range).map π.rangeRestrict := by
      change _ ∈ (T : Subgroup π.range)
      rw [hT]
      exact Subgroup.mem_top _
    obtain ⟨a, ha, ea⟩ := hmem
    obtain ⟨u, rfl⟩ := f.rangeRestrict_surjective a
    exact ⟨u, ha, congrArg Subtype.val ea⟩
  choose w hw using hw
  refine ⟨w, ?_, ?_⟩
  · intro j hj hp i
    exact congrArg (fun z => (z ⟨⟨j, hj⟩, hp⟩).val) (hw i).2
  · intro j hj
    let g : Word k →* S := FreeGroup.lift fun i => ⟨f.rangeRestrict (w i), (hw i).1⟩
    let r : S →* PermAt j :=
      (Pi.evalMonoidHom _ ⟨j, hj⟩).comp (f.range.subtype.comp (S : Subgroup f.range).subtype)
    have eq : FreeGroup.lift (fun i => eval j (w i)) = r.comp g :=
      FreeGroup.ext_hom _ _ (by intro i; simp [g, r, f])
    rw [eq]
    exact (S.isPGroup'.of_surjective r.rangeRestrict r.rangeRestrict_surjective).to_le (by
      rintro _ ⟨u, rfl⟩
      exact ⟨g u, rfl⟩)

lemma coordinate {k p : ℕ} (v : Fin k → AllValues k) (j : Test k)
    (h : IsPGroup p (FreeGroup.lift (fun i => v i j)).range) :
    ∃ q : PTest k p, ∀ a b : Word k, eval q.val a = eval q.val b →
      FreeGroup.lift v a j = FreeGroup.lift v b j := by
  classical
  let f : Word k →* PermAt j := FreeGroup.lift fun i => v i j
  letI : Fintype f.range := Fintype.ofFinite _
  let e := Fintype.equivFin f.range
  let c : f.range →* Equiv.Perm (Fin (Fintype.card f.range)) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom f.range f.range)
  have hc : Function.Injective c := e.permCongrHom.injective.comp MulAction.toPerm_injective
  let t : Test k := ⟨Fintype.card f.range, fun i => c (f.rangeRestrict (FreeGroup.of i))⟩
  have ht : eval t = c.comp f.rangeRestrict :=
    FreeGroup.ext_hom _ _ (by intro i; simp [eval, t])
  have hp : IsPGroup p (eval t).range := by
    rw [ht]
    exact h.of_surjective _ (MonoidHom.rangeRestrict_surjective c) |>.to_le (by
      rintro _ ⟨u, rfl⟩
      exact ⟨f.rangeRestrict u, rfl⟩)
  refine ⟨⟨t, hp⟩, fun a b hab => ?_⟩
  change eval t a = eval t b at hab
  rw [ht] at hab
  have eq : (Pi.evalMonoidHom PermAt j).comp (FreeGroup.lift v) = f :=
    FreeGroup.ext_hom _ _ (by intro i; simp [f])
  exact congrArg Subtype.val (hc hab) |> fun hab' => by
    change f a = f b at hab'
    rw [← eq] at hab'
    exact hab'

lemma liftRestrict {k p : ℕ} {v : Fin k → AllValues k}
    (hv : ∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i)) :
    (restrictP k p).comp (FreeGroup.lift v) = pEval k p :=
  FreeGroup.ext_hom _ _ (by intro i; simpa using hv i)

end OMA.P_mo_324430

open OMA.P_mo_324430

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_324430.main := by
  classical
  intro k p hp
  letI : Fact p.Prime := ⟨hp⟩
  letI : Nonempty (Test k) := ⟨⟨0, fun _ => 1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Test k)
  choose w hw using fun n => finiteApprox (p := p) ((Finset.range n).image e)
  obtain ⟨a, φ, hm, hl⟩ := subseq (fun n (j : Test k) (i : Fin k) => eval j (w n i))
  let v : Fin k → AllValues k := fun i j => a j i
  have hlim (j : Test k) : ∃ N, ∀ n ≥ N, ∀ i, eval j (w (φ n) i) = v i j := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl j)
    exact ⟨N, fun n hn i => congrFun (hN n hn) i⟩
  have hmem (j : Test k) : ∃ N, ∀ n ≥ N, j ∈ (Finset.range (φ n)).image e := by
    obtain ⟨m, rfl⟩ := he j
    exact ⟨m + 1, fun n hn => Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_of_succ_le hn) hm.le_apply), rfl⟩⟩
  have hvp (j : Test k) : IsPGroup p (FreeGroup.lift (fun i => v i j)).range := by
    obtain ⟨N, hN⟩ := hlim j
    obtain ⟨M, hM⟩ := hmem j
    have eq := funext (hN (max N M) (le_max_left _ _))
    rw [← eq]
    exact (hw _).2 j (hM _ (le_max_right _ _))
  have hvr (i : Fin k) : restrictP k p (v i) = pEval k p (FreeGroup.of i) := by
    funext q
    obtain ⟨N, hN⟩ := hlim q.val
    obtain ⟨M, hM⟩ := hmem q.val
    exact (hN _ (le_max_left N M) i).symm.trans
      ((hw _).1 q.val (hM _ (le_max_right N M)) q.property i)
  have hvg (i : Fin k) : v i ∈ Completion k := by
    intro s
    have hh : ∀ᶠ n in atTop, ∀ j ∈ s, eval j (w (φ n) i) = v i j :=
      (eventually_all_finset s).mpr fun j _ => (hl j).mono fun n hn => congrFun hn i
    obtain ⟨n, hn⟩ := hh.exists
    exact ⟨w (φ n) i, hn⟩
  let F : Word k →* AllValues k := FreeGroup.lift v
  have Fm (u : Word k) : F u ∈ Completion k := by
    let l : Word k →* Completion k := FreeGroup.lift fun i => ⟨v i, hvg i⟩
    have eq : F = (Completion k).subtype.comp l :=
      FreeGroup.ext_hom _ _ (by intro i; simp [F, l])
    rw [eq]
    exact (l u).property
  refine ⟨fun n => w (φ n), v, hlim, hvp, hvr, ?_, ?_⟩
  · intro z hz s
    obtain ⟨u, hu⟩ := hz s
    obtain ⟨b, hb⟩ := Fm u s
    exact ⟨b, fun j hj => (hb j hj).trans (hu j hj)⟩
  have hr := liftRestrict hvr
  let r : Generated v →* PCompletion k p :=
    ((restrictP k p).comp (Generated v).subtype).codRestrict _ (by
      intro z s
      obtain ⟨u, hu⟩ := z.property (s.image Subtype.val)
      refine ⟨u, fun j hj => ?_⟩
      have eq := DFunLike.congr_fun hr u
      exact (congrFun eq j).symm.trans (hu j.val (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
  have hcoord (j : Test k) : ∃ q : PTest k p, ∀ x y : Generated v,
      x.val q.val = y.val q.val → x.val j = y.val j := by
    obtain ⟨q, hq⟩ := coordinate v j (hvp j)
    refine ⟨q, fun x y hxy => ?_⟩
    obtain ⟨u, hu⟩ := x.property {q.val, j}
    obtain ⟨b, hb⟩ := y.property {q.val, j}
    have eq : eval q.val u = eval q.val b := by
      have hru := congrFun (DFunLike.congr_fun hr u) q
      have hrb := congrFun (DFunLike.congr_fun hr b) q
      exact hru.symm.trans ((hu _ (by simp)).trans (hxy.trans ((hb _ (by simp)).symm.trans hrb)))
    exact (hu j (by simp)).symm.trans ((hq u b eq).trans (hb j (by simp)))
  have hinj : Function.Injective r := by
    intro x y h
    apply Subtype.ext
    funext j
    obtain ⟨q, hq⟩ := hcoord j
    exact hq x y (congrFun (congrArg Subtype.val h) q)
  have hsurj : Function.Surjective r := by
    intro x
    choose u hu using fun n => x.property
      (((Finset.range n).image e).preimage Subtype.val (by
        intro a _ b _ h; exact Subtype.ext h))
    obtain ⟨z, ψ, hψ, hz⟩ := subseq (fun n => F (u n))
    have zm : z ∈ Generated v := by
      intro t
      obtain ⟨n, hn⟩ := ((eventually_all_finset t).mpr (fun j _ => hz j)).exists
      exact ⟨u (ψ n), hn⟩
    refine ⟨⟨z, zm⟩, Subtype.ext (funext fun j => ?_)⟩
    obtain ⟨m, hm⟩ := he j.val
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hz j.val)
    let n := max N (m + 1)
    have hj : j ∈ ((Finset.range (ψ n)).image e).preimage Subtype.val (by
        intro a _ b _ h; exact Subtype.ext h) := by
      apply Finset.mem_preimage.mpr
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr
        (lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right N _)) hψ.le_apply), hm⟩
    exact (hN n (le_max_left _ _)).symm.trans
      ((congrFun (DFunLike.congr_fun hr (u (ψ n))) j).trans (hu _ j hj))
  let E := MulEquiv.ofBijective r ⟨hinj, hsurj⟩
  refine ⟨E.symm.toMonoidHom, ?_, E.symm.surjective, ?_⟩
  · intro x j
    exact congrFun (congrArg Subtype.val (E.apply_symm_apply x)) j
  · intro j
    obtain ⟨q, hq⟩ := hcoord j
    refine ⟨q, fun x y h => hq _ _ ?_⟩
    exact (congrFun (congrArg Subtype.val (E.apply_symm_apply x)) q).trans
      (h.trans (congrFun (congrArg Subtype.val (E.apply_symm_apply y)) q).symm)
