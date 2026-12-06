import OMAStatements.S_mo_281428
import Mathlib
open OMA.S_mo_281428
namespace Construction
variable {R G : Type} [Ring R] [Group G] {a : G →* R ≃+* R} {M : ModuleCat.{0} R} (b : Act a M)
private lemma singleF (g : G) (x : M) (r : R) : liftMap b g (Finsupp.single x r) = Finsupp.single (b.f g x) (a g r) := by
  simp [liftMap, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapDomain.addMonoidHom_apply]
private lemma evF (g : G) (x : M →₀ R) : ev M (liftMap b g x) = b.f g (ev M x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i r => simp [singleF, ev, b.semi]
private lemma semiF (g : G) (r : R) (x : M →₀ R) : liftMap b g (r • x) = a g r • liftMap b g x := by
  have hs (r s : R) (i : M) : r • Finsupp.single i s = Finsupp.single i (r*s) := by
    classical
    ext j
    by_cases h : i = j <;> simp [Finsupp.smul_apply, Finsupp.single_apply, h, smul_eq_mul]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [smul_add, hx, hy]
  | single i s => rw [hs, singleF, singleF, hs, map_mul]
private noncomputable def nextAct : Act a (syz M) where
  f g := { toFun := fun x => ⟨liftMap b g x.val, by rw [LinearMap.mem_ker, evF, LinearMap.mem_ker.mp x.property, map_zero]⟩
           map_zero' := Subtype.ext (map_zero _)
           map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  one x := by
    apply Subtype.ext
    change liftMap b 1 x.val = x.val
    generalize x.val = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single i r => simp [singleF, b.one]
  mul g h x := by
    apply Subtype.ext
    change liftMap b (g*h) x.val = liftMap b g (liftMap b h x.val)
    generalize x.val = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single i r => simp [singleF, b.mul, RingAut.mul_apply]
  semi g r x := Subtype.ext (semiF b g r x.val)
private noncomputable def tower : (n : ℕ) → Act a (stage M n)
  | 0 => b
  | n+1 => nextAct (tower n)
variable {X : Type} [AddCommGroup X]
private lemma redStable [Module R X] (J : Ideal R) (hj : ∀ g r, r ∈ J → a g r ∈ J) (g : G) (f : X →+ X) (hf : ∀ (r : R) x, f (r • x) = a g r • f x) (x : X) (hx : x ∈ red J) : f x ∈ red J := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz => obtain ⟨r, hr, y, rfl⟩ := hz; rw [hf]; exact AddSubgroup.subset_closure ⟨_, hj _ _ hr, _, rfl⟩
  | zero => simp
  | add x y _ _ h k => simpa using (red J).add_mem h k
  | neg x _ h => simpa using (red J).neg_mem h
private def restrictA (u : Action G X) (K : AddSubgroup X) (hv : ∀ g x, x ∈ K → u.f g x ∈ K) : Action G K where
  f g := { toFun := fun x => ⟨_, hv g x x.property⟩
           map_zero' := Subtype.ext (map_zero _)
           map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  one x := Subtype.ext (u.one _)
  mul g h x := Subtype.ext (u.mul _ _ _)
private def quotientA (u : Action G X) (K : AddSubgroup X) (hv : ∀ g x, x ∈ K → u.f g x ∈ K) : Action G (X ⧸ K) where
  f g := QuotientAddGroup.map K K (u.f g) (fun {x} hx => hv g x hx)
  one x := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk (s := K)) (u.one z)
  mul g h x := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk (s := K)) (u.mul g h z)
variable (J : Ideal R) (hj : ∀ g r, r ∈ J → a g r ∈ J)
private noncomputable def repA : Action G (reps J M) := restrictA (nextAct b).toAction (reps J M) (fun g x hx => redStable J hj g (liftMap b g) (semiF b g) x.val hx)
private noncomputable def posA : Action G (reps J M ⧸ rels J M) := quotientA (repA b J hj) (rels J M) (fun g x hx => redStable J hj g ((nextAct b).f g) ((nextAct b).semi g) x.val hx)
end Construction
open Construction
theorem OMA.solution : type_of% @OMA.S_mo_281428.main := by
  intro S G _ _ a J _ hj N b
  let c := tower b
  let d := quotientA b.toAction (red J) (fun g => redStable J hj g (b.f g) (b.semi g))
  refine ⟨c, d, fun n => posA (c n) J hj, rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro n g x
  exact ⟨(repA (c n) J hj).f g x, rfl, rfl⟩
