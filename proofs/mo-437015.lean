import OMAStatements.S_mo_437015
import Mathlib

/-!
Positive monomials contain a positive generator. In a localized chart a covector
is nonnegative precisely when its value at the chosen generator is minimal.
-/

open OMA.S_mo_437015 Set in
theorem OMA.solution : type_of% @OMA.S_mo_437015.main := by
  classical
  intro d s e P hP _ w hw hex
  subst P
  let P := AddSubmonoid.closure (range e)
  have gen (i) : e i ∈ P := AddSubmonoid.subset_closure ⟨i, rfl⟩
  have hc (a) : a ∈ centre P w ↔ ∃ i, 0 < w (e i) ∧ ∃ p ∈ P, a = e i + p := by
    constructor
    · rintro ⟨ha, hp⟩
      change a ∈ AddSubmonoid.closure (range e) at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨i, hp, 0, P.zero_mem, (add_zero _).symm⟩
      | zero => simp at hp
      | add x y hx hy ih jh =>
        rw [map_add] at hp
        by_cases h : 0 < w x
        · obtain ⟨i, hi, p, hm, rfl⟩ := ih h
          exact ⟨i, hi, p+y, P.add_mem hm hy, add_assoc ..⟩
        · obtain ⟨i, hi, p, hm, rfl⟩ := jh (by linarith)
          exact ⟨i, hi, x+p, P.add_mem hx hm, by abel⟩
    · rintro ⟨i, hi, p, hp, rfl⟩
      exact ⟨P.add_mem (gen i) hp, by rw [map_add]; linarith [hw p hp]⟩
  have chartEq (i) (hi : 0 < w (e i)) : chartCone P w (e i) =
      {v ∈ cone P | ∀ j, 0 < w (e j) → v (e i) ≤ v (e j)} := by
    ext v
    constructor
    · intro hv
      constructor
      · intro p hp
        apply hv p
        refine ⟨0, ?_⟩
        simp only [zero_smul, add_zero, Nat.cast_zero]
        exact AddSubmonoid.subset_closure (Or.inl ⟨p, hp, rfl⟩)
      · intro j hj
        have h : e j - e i ∈ chart P w (e i) := by
          refine ⟨1, ?_⟩
          simp only [one_smul, sub_add_cancel, Nat.cast_one]
          exact AddSubmonoid.subset_closure (Or.inr ⟨e j, ⟨gen j, hj⟩, rfl⟩)
        simpa using hv _ h
    · rintro ⟨hv, hmin⟩ m ⟨n, hn⟩
      have bound (z : Character d × ℤ) (hz : z ∈ rees P w) :
          (z.2 : ℝ) * v (e i) ≤ v z.1 := by
        induction hz using AddSubmonoid.closure_induction with
        | mem z hz =>
          rcases hz with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
          · simpa using hv a ha
          · obtain ⟨j, hj, p, hp, rfl⟩ := (hc a).mp ha
            simp only [Int.cast_one, one_mul, map_add]
            linarith [hmin j hj, hv p hp]
        | zero => simp
        | add x y _ _ hx hy =>
          simp only [Prod.snd_add, Int.cast_add, Prod.fst_add, map_add, add_mul]
          exact add_le_add hx hy
      have hh := bound _ hn
      change ((n : ℤ) : ℝ) * v (e i) ≤ v (m + n • e i) at hh
      rw [map_add, map_nsmul] at hh
      simp only [Int.cast_natCast, nsmul_eq_mul] at hh
      linarith
  refine ⟨hc, chartEq, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion]
    constructor
    · intro hv
      let S := Finset.univ.filter fun i => 0 < w (e i)
      have hs : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      obtain ⟨i, hi, hm⟩ := S.exists_min_image (fun j => v (e j)) hs
      have h := (Finset.mem_filter.mp hi).2
      refine ⟨i, h, ?_⟩
      rw [chartEq i h]
      exact ⟨hv, fun j hj => hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    · rintro ⟨i, hi, hv⟩
      rw [chartEq i hi] at hv
      exact hv.1
  · intro i j hi hj
    rw [chartEq i hi, chartEq j hj]
    ext v
    change ((_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ _) ∧ v (e j - e i) = 0
    rw [map_sub]
    constructor
    · rintro ⟨h, _, hm⟩
      exact ⟨h, by linarith [h.2 j hj, hm i hi]⟩
    · rintro ⟨h, heq⟩
      exact ⟨h, h.1, fun k hk => by linarith [h.2 k hk]⟩
