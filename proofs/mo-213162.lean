import OMAStatements.S_mo_213162
import Mathlib

theorem mo213162_dvd {R : Type} [CommRing R] [IsDomain R] {ι : Type} [DecidableEq ι]
    (x : ι → R) (s : Finset ι) (hp : ∀ i ∈ s, Prime (x i))
    (hnd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ x i ∣ x j) (r : R) (hr : ∀ i ∈ s, x i ∣ r) :
    ∏ i ∈ s, x i ∣ r := by
  induction s using Finset.induction_on generalizing r with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : ∏ i ∈ s, x i ∣ r :=
      ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj => hnd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) r
        (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    obtain ⟨k, rfl⟩ := h1
    have hpa := hp a (Finset.mem_insert_self a s)
    rcases hpa.dvd_or_dvd (hr a (Finset.mem_insert_self a s)) with h2 | h2
    · exfalso
      obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff hpa _).mp h2
      exact hnd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (by rintro rfl; exact ha hj) hd
    · rw [mul_comm _ k]
      exact mul_dvd_mul h2 (dvd_refl _)

theorem OMA.solution : type_of% @OMA.S_mo_213162.main := by
  intro R _ _ n p h x hp hnd W e Q T
  have he : ∀ w : W, e w ≠ 0 := fun w =>
    Finset.prod_ne_zero_iff.mpr fun i hi => (hp i (Finset.mem_sdiff.mp hi).1).ne_zero
  have hle : ∀ (i : {i // i ∈ h}) (w : {w : W // i.val ∉ w.val}),
      Ideal.span {e w.val} ≤ LinearMap.ker (Submodule.mkQ (Ideal.span {x i.val})) := by
    intro i w
    rw [Submodule.ker_mkQ, Ideal.span_singleton_le_span_singleton]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨i.2, w.2⟩)
  let a : (W → R) →ₗ[R] (W → R) := LinearMap.pi fun w => e w • LinearMap.proj w
  let b : (W → R) →ₗ[R] Q :=
    LinearMap.pi fun w => (Submodule.mkQ (Ideal.span {e w})) ∘ₗ LinearMap.proj w
  let c : Q →ₗ[R] T := LinearMap.pi fun i => LinearMap.pi fun w =>
    (Submodule.liftQ (Ideal.span {e w.val}) (Submodule.mkQ (Ideal.span {x i.val})) (hle i w)) ∘ₗ
      LinearMap.proj w.val
  have hb : ∀ u w, b u w = Ideal.Quotient.mk (Ideal.span {e w}) (u w) := fun u w => rfl
  have hc : ∀ u i w, c (b u) i w = Ideal.Quotient.mk (Ideal.span {x i.val}) (u w.val) :=
    fun u i w => rfl
  have hbs : Function.Surjective b := by
    intro q
    choose u hu using fun w => Ideal.Quotient.mk_surjective (q w)
    exact ⟨u, funext fun w => (hb u w).trans (hu w)⟩
  refine ⟨a, b, c, fun u w => rfl, hb, hc, ?_, ?_, hbs, ?_⟩
  · intro u v huv
    funext w
    have h1 : e w * u w = e w * v w := congrFun huv w
    exact mul_left_cancel₀ (he w) h1
  · intro y
    constructor
    · intro hy
      have h2 : ∀ w, e w ∣ y w := fun w => by
        have h1 : b y w = 0 := congrFun hy w
        rw [hb] at h1
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
      choose u hu using h2
      exact ⟨u, funext fun w => (hu w).symm⟩
    · rintro ⟨u, rfl⟩
      funext w
      show b (a u) w = 0
      rw [hb]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨u w, rfl⟩)
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨u, rfl⟩ := hbs q
    funext w
    refine (hb u w).trans ?_
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_)
    apply mo213162_dvd x (h \ w.val) (fun i hi => hp i (Finset.mem_sdiff.mp hi).1)
      (fun i hi j hj => hnd i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1)
    intro i hi
    have h1 : c (b u) ⟨i, (Finset.mem_sdiff.mp hi).1⟩ ⟨w, (Finset.mem_sdiff.mp hi).2⟩ = 0 :=
      congrFun (congrFun hq ⟨i, (Finset.mem_sdiff.mp hi).1⟩) ⟨w, (Finset.mem_sdiff.mp hi).2⟩
    rw [hc] at h1
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
