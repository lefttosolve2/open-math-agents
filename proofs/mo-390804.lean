import OMAStatements.S_mo_390804
import Mathlib

-- Problem: mo-390804
-- Upstream: https://mathoverflow.net/questions/390804
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_390804

open OMA.S_mo_390804

def diagEmb (m : Nat) : FreeGroup (Fin 2) →* FreeGroup (Fin (2 + m)) :=
  FreeGroup.map (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin (2 + m)))

theorem diag_apply {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (w : FreeGroup (Fin 2)) :
    mikhailovaHom R (diagEmb m w) = (w, w) := by
  have h : (mikhailovaHom R).comp (diagEmb m) =
      (MonoidHom.id _).prod (MonoidHom.id _) := by
    ext a
    · fin_cases a <;> simp [mikhailovaHom, mikhailovaGen, diagEmb, FreeGroup.lift_apply_of]
    · fin_cases a <;> simp [mikhailovaHom, mikhailovaGen, diagEmb, FreeGroup.lift_apply_of]
  have := congrArg (fun f => f w) h
  simpa using this

theorem gen_apply {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (i : Fin m) :
    mikhailovaHom R (FreeGroup.of ⟨i.val + 2, by omega⟩) = (1, R i) := by
  simp [mikhailovaHom, mikhailovaGen, FreeGroup.lift_apply_of]

theorem fiber {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (u v : FreeGroup (Fin 2)) :
    (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (u, v)) ↔
      u⁻¹ * v ∈ Subgroup.normalClosure (Set.range R) := by
  set N := Subgroup.normalClosure (Set.range R) with hN
  constructor
  · rintro ⟨g, hg⟩
    have key : ∀ g : FreeGroup (Fin (2 + m)),
        ((mikhailovaHom R g).1)⁻¹ * (mikhailovaHom R g).2 ∈ N := by
      intro g
      induction g using FreeGroup.induction_on with
      | C1 => simp
      | of x =>
        simp only [mikhailovaHom, FreeGroup.lift_apply_of, mikhailovaGen]
        split_ifs with h
        · simp
        · simp only [inv_one, one_mul]
          exact Subgroup.subset_normalClosure ⟨_, rfl⟩
      | inv_of x hx =>
        simp only [map_inv, Prod.fst_inv, Prod.snd_inv, inv_inv] at hx ⊢
        set a := (mikhailovaHom R (FreeGroup.of x)).1
        set c := (mikhailovaHom R (FreeGroup.of x)).2
        have : a * c⁻¹ = a * (a⁻¹ * c)⁻¹ * a⁻¹ := by group
        rw [this]
        exact Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hx) a
      | mul x y hx hy =>
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul] at hx hy ⊢
        set a := (mikhailovaHom R x).1
        set c := (mikhailovaHom R x).2
        set b := (mikhailovaHom R y).1
        set d := (mikhailovaHom R y).2
        have : (a * b)⁻¹ * (c * d) = (b⁻¹ * (a⁻¹ * c) * b⁻¹⁻¹) * (b⁻¹ * d) := by group
        rw [this]
        exact N.mul_mem (Subgroup.Normal.conj_mem inferInstance _ hx _) hy
    have := key g
    rw [hg] at this
    exact this
  · intro hn
    let K : Subgroup (FreeGroup (Fin 2)) :=
      (mikhailovaHom R).range.comap (MonoidHom.inr (FreeGroup (Fin 2)) (FreeGroup (Fin 2)))
    have hK : K.Normal := by
      constructor
      intro w hw c
      obtain ⟨g, hg⟩ := hw
      refine ⟨diagEmb m c * g * (diagEmb m c)⁻¹, ?_⟩
      simp only [map_mul, map_inv, diag_apply, hg, MonoidHom.inr_apply]
      ext <;> simp
    have hle : N ≤ K := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      exact ⟨_, gen_apply R i⟩
    obtain ⟨g, hg⟩ := hle hn
    refine ⟨diagEmb m u * g, ?_⟩
    simp only [MonoidHom.inr_apply] at hg
    rw [map_mul, diag_apply, hg]
    ext <;> simp

theorem comm_not_mem :
    FreeGroup.of (0 : Fin 2) ∉ Subgroup.normalClosure (Set.range commRelator) := by
  let ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)
  have hle : Subgroup.normalClosure (Set.range commRelator) ≤ ψ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    simp [ψ, commRelator, FreeGroup.lift_apply_of, MonoidHom.mem_ker]
  intro h
  have := hle h
  rw [MonoidHom.mem_ker] at this
  simp [ψ, FreeGroup.lift_apply_of] at this

end OMA.Aux_mo_390804

open OMA.Aux_mo_390804 in
theorem OMA.solution : type_of% @OMA.S_mo_390804.main := by
  refine ⟨fun m => ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩, fun m R u v => fiber R u v, ?_, ?_⟩
  · intro m R
    refine ⟨fun w => by rw [fiber]; simp, fun u v => by rw [fiber, fiber]; simp, ?_⟩
    constructor
    · rintro ⟨dec, hdec⟩
      refine ⟨fun w => dec (1, w), fun w => ?_⟩
      rw [hdec, fiber]; simp
    · rintro ⟨decW, hdec⟩
      refine ⟨fun h => decW (h.1⁻¹ * h.2), fun h => ?_⟩
      rw [hdec, ← fiber]
  · refine ⟨⟨FreeGroup.of 2, ?_⟩, ?_, ?_⟩
    · simp [OMA.S_mo_390804.mikhailovaHom, OMA.S_mo_390804.mikhailovaGen,
        FreeGroup.lift_apply_of, OMA.S_mo_390804.commRelator]
    · refine (fiber (m := 1) OMA.S_mo_390804.commRelator _ _).2 ?_
      have : (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) =
          (FreeGroup.of 0)⁻¹ * (OMA.S_mo_390804.commRelator 0)⁻¹ * (FreeGroup.of 0)⁻¹⁻¹ := by
        simp only [OMA.S_mo_390804.commRelator]; group
      rw [this]
      exact Subgroup.Normal.conj_mem inferInstance _
        (Subgroup.inv_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self (0 : Fin 1)))) _
    · intro h
      have := (fiber (m := 1) OMA.S_mo_390804.commRelator _ _).1 h
      simp only [inv_one, one_mul] at this
      exact comm_not_mem this
