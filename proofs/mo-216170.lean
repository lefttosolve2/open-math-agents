import OMAStatements.S_mo_216170
import Mathlib

open Set
open scoped unitInterval Topology

namespace OMA.P216170
open OMA.S_mo_216170

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem cof_closed [T2Space X] {S : Set X} (h : IsCofibration S) : IsClosed S := by
  obtain ⟨r, h1, h2⟩ := h
  have e : S = {x | r ((1 : I), x) = ((1 : I), x)} := by
    ext x
    refine ⟨fun hx => h1 _ (Or.inr hx), fun hx => ?_⟩
    rcases h2 ((1 : I), x) with h | h
    · rw [hx] at h
      simpa using congrArg Subtype.val h
    · rw [hx] at h; exact h
  rw [e]
  exact isClosed_eq (r.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    (Continuous.prodMk continuous_const continuous_id)

theorem part_open {J : Type} (S : J → Set X) (hS : LocallyFinite S) (hu : ∀ x, ∃! j, x ∈ S j)
    (hc : ∀ j, IsClosed (S j)) (j : J) : IsOpen (S j) := by
  rw [← isClosed_compl_iff]
  convert (hS.comp_injective (Subtype.val_injective (p := (· ≠ j)))).isClosed_iUnion
    (fun k => hc _) using 1
  ext x
  simp only [mem_compl_iff, mem_iUnion, Function.comp, Subtype.exists, exists_prop]
  constructor
  · intro hx
    obtain ⟨k, hk, -⟩ := hu x
    exact ⟨k, fun e => hx (e ▸ hk), hk⟩
  · rintro ⟨k, hkj, hk⟩ hx
    exact hkj ((hu x).unique hk hx)

theorem fib_glue {J : Type} (f : C(X, Y)) (S : J → Set X) (hu : ∀ x, ∃! j, x ∈ S j)
    (ho : ∀ j, IsOpen (S j)) (hf : ∀ j, IsFibration (restrictTo f (S j))) : IsFibration f := by
  intro Z _ u H hH
  choose idx hidx using fun x => (hu x).exists
  have key : ∀ j, ∃ L : C(I × {z : Z // u z ∈ S j}, S j),
      (∀ z, L (0, z) = ⟨u z.1, z.2⟩) ∧ ∀ p, f (L p) = H (p.1, p.2.1) := fun j =>
    hf j {z : Z // u z ∈ S j}
      ⟨fun z => ⟨u z.1, z.2⟩, (u.continuous.comp continuous_subtype_val).subtype_mk _⟩
      ⟨fun p => H (p.1, p.2.1), H.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
      (fun z => hH z.1)
  choose Lj hL0 hLH using key
  let Lf : I × Z → X := fun p => (Lj (idx (u p.2)) (p.1, ⟨p.2, hidx _⟩)).1
  have eqL : ∀ j p (h : u p.2 ∈ S j), Lf p = (Lj j (p.1, ⟨p.2, h⟩)).1 := by
    intro j p h
    obtain rfl := (hu _).unique (hidx _) h
    rfl
  have hcont : Continuous Lf := by
    rw [continuous_iff_continuousAt]
    intro p
    have hon : ContinuousOn Lf {q : I × Z | u q.2 ∈ S (idx (u p.2))} := by
      rw [continuousOn_iff_continuous_restrict]
      refine (continuous_congr fun q : ↥{q : I × Z | u q.2 ∈ S (idx (u p.2))} => eqL _ q.1 q.2).mpr ?_
      exact continuous_subtype_val.comp ((Lj _).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
    exact hon.continuousAt (((ho _).preimage (u.continuous.comp continuous_snd)).mem_nhds (hidx _))
  refine ⟨⟨Lf, hcont⟩, fun z => ?_, fun p => ?_⟩
  · show Lf (0, z) = u z
    rw [eqL _ (0, z) (hidx _), hL0]
  · show f (Lf p) = H p
    rw [eqL _ p (hidx _)]
    exact hLH _ _

/-- `τ a t = a + t - a t`, a path from `a` to `1`. -/
def tau (a t : I) : I := σ (σ a * σ t)

theorem tau_cont : Continuous (fun p : I × I => tau p.1 p.2) :=
  unitInterval.continuous_symm.comp ((unitInterval.continuous_symm.comp continuous_fst).mul
    (unitInterval.continuous_symm.comp continuous_snd))

theorem tau_zero (a : I) : tau a 0 = a := by simp [tau]
theorem tau_one (a : I) : tau a 1 = 1 := by simp [tau]
theorem tau_one_left (t : I) : tau 1 t = 1 := by simp [tau]
theorem tau_zero_left (t : I) : tau 0 t = t := by simp [tau]

end OMA.P216170

open OMA.S_mo_216170 OMA.P216170 in
theorem OMA.solution : type_of% @OMA.S_mo_216170.main := by
  intro X Y J _ _ _ f S hS hu hcof hfib y
  have hopen := part_open S hS hu (fun j => cof_closed (hcof j))
  have hF : IsFibration f := fib_glue f S hu hopen hfib
  obtain ⟨L, hL0, hLH⟩ := hF (HomotopyFiber f y)
    ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
    ⟨fun p => p.2.1.2 p.1, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)⟩
    (fun z => z.2.1)
  have hLH' : ∀ s z, f (L (s, z)) = z.1.2 s := fun s z => hLH (s, z)
  have hL0' : ∀ z, L (0, z) = z.1.1 := fun z => hL0 z
  have hr : ∀ z : HomotopyFiber f y, f (L (1, z)) = y := fun z => by rw [hLH']; exact z.2.2
  let r : C(HomotopyFiber f y, Fiber f y) :=
    ⟨fun z => ⟨L (1, z), hr z⟩,
      (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hr⟩
  refine ⟨r, ?_, ?_⟩
  · -- fiber side
    let c := comparison f y
    refine ⟨⟨⟨fun p => ⟨L (σ p.1, c p.2), by rw [hLH']; rfl⟩, ?_⟩, ?_, ?_⟩⟩
    · exact (L.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (c.continuous.comp continuous_snd))).subtype_mk _
    · intro x
      apply Subtype.ext
      show L (σ 0, c x) = L (1, c x)
      rw [unitInterval.symm_zero]
    · intro x
      apply Subtype.ext
      simp only [ContinuousMap.coe_mk, unitInterval.symm_one, ContinuousMap.id_apply]
      exact hL0' _
  · -- homotopy fiber side
    let Φ : C((I × HomotopyFiber f y) × I, Y) :=
      ⟨fun q => q.1.2.1.2 (tau (σ q.1.1) q.2), continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (tau_cont.comp ((unitInterval.continuous_symm.comp
            (continuous_fst.comp continuous_fst)).prodMk continuous_snd)))⟩
    refine ⟨⟨⟨fun p => ⟨(L (σ p.1, p.2), Φ.curry p), ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · show p.2.1.2 (tau (σ p.1) 0) = f (L (σ p.1, p.2))
      rw [tau_zero, hLH']
    · show p.2.1.2 (tau (σ p.1) 1) = y
      rw [tau_one]; exact p.2.2.2
    · exact ((L.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)).prodMk Φ.curry.continuous).subtype_mk _
    · intro z
      apply Subtype.ext
      apply Prod.ext
      · simp [r, comparison]
      · ext t
        show z.1.2 (tau (σ 0) t) = y
        rw [unitInterval.symm_zero, tau_one_left]; exact z.2.2
    · intro z
      apply Subtype.ext
      apply Prod.ext
      · show L (σ 1, z) = z.1.1
        rw [unitInterval.symm_one]; exact hL0' z
      · ext t
        show z.1.2 (tau (σ 1) t) = z.1.2 t
        rw [unitInterval.symm_one, tau_zero_left]
